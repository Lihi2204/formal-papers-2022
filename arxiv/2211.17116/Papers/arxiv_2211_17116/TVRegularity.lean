module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng
   Lin, Zaiwei Chen, Adam Wierman, "Global Convergence of Localized Policy Iteration in
   Networked Multi-Agent Reinforcement Learning", arXiv:2211.17116 (v1),
   https://arxiv.org/abs/2211.17116. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17116.Bellman
public import PaperLib.InformationTheory.Entropy.FannesAudenaert
public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite PMF Total Variation, Regularity, Entropy Lipschitzness, and Product Bounds

This module formalizes finite total variation distance `pmfTvDist` on `PMF α`, expectation and
`PMF.bind` contraction bounds, $\sigma$-regularity `IsSigmaRegular` (formulated without division by
zero via `d a ≤ exp σ * d a'`), Lipschitz continuity of Shannon entropy on $\sigma$-regular
distributions, and the product-distribution expectation difference bound.

## Main declarations

* `Papers.arxiv_2211_17116.pmfTvDist`: total variation distance on finite `PMF α`.
* `Papers.arxiv_2211_17116.abs_expect_sub_le_pmfTvDist_of_osc`,
  `Papers.arxiv_2211_17116.pmfTvDist_bind_left_le`,
  `Papers.arxiv_2211_17116.pmfTvDist_bind_right_le`: TV expectation and pushforward contraction
  inequalities.
* `Papers.arxiv_2211_17116.IsSigmaRegular`, `Papers.arxiv_2211_17116.entropy_lipschitz`:
  $\sigma$-regularity of finite PMFs and entropy Lipschitzness $|H(d) - H(d')| \le \sigma\,
  \mathrm{TV}(d, d')$.
* `Papers.arxiv_2211_17116.pmfTvDist_prodPMF_expect_le`: product-distribution expectation
  difference bound in terms of single-site oscillations.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 2.3: `IsSigmaRegular`.
* Appendix C:
  `entropy_lipschitz`, `pmfTvDist_prodPMF_expect_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset ProbabilityTheory InformationTheory

namespace Papers.arxiv_2211_17116

section PMFTVAndRegularity

/-- Total variation distance $\mathrm{TV}(p, q) = \frac{1}{2} \sum_x |p(x) - q(x)|$ between two
finite PMFs, defined via `InformationTheory.pmfTVDist`. -/
public noncomputable abbrev pmfTvDist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  InformationTheory.pmfTVDist p q

lemma pmfTvDist_def {α : Type*} [Fintype α] (p q : PMF α) :
    pmfTvDist p q = tvDistVec (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  change InformationTheory.pmfTVDist p q = _
  rw [InformationTheory.pmfTVDist_def, tvDistVec_def]

lemma pmfTvDist_nonneg {α : Type*} [Fintype α] (p q : PMF α) : 0 ≤ pmfTvDist p q :=
  InformationTheory.pmfTVDist_nonneg p q

@[grind =]
lemma pmfTvDist_self {α : Type*} [Fintype α] (p : PMF α) : pmfTvDist p p = 0 :=
  InformationTheory.pmfTVDist_self p

lemma pmfTvDist_comm {α : Type*} [Fintype α] (p q : PMF α) : pmfTvDist p q = pmfTvDist q p :=
  InformationTheory.pmfTVDist_comm p q

lemma pmfTvDist_triangle {α : Type*} [Fintype α] (p r q : PMF α) :
    pmfTvDist p q ≤ pmfTvDist p r + pmfTvDist r q :=
  InformationTheory.pmfTVDist_triangle p r q

lemma pmfTvDist_le_one {α : Type*} [Fintype α] (p q : PMF α) : pmfTvDist p q ≤ 1 :=
  InformationTheory.pmfTVDist_le_one p q

lemma pmfTvDist_eq_sum_max_sub_zero {α : Type*} [Fintype α] (p q : PMF α) :
    pmfTvDist p q = ∑ x : α, max ((p x).toReal - (q x).toReal) 0 :=
  tvDistVec_eq_sum_max_sub_zero (p.sum_toReal_eq_one.trans q.sum_toReal_eq_one.symm)

lemma pmfTvDist_eq_sup' {α : Type*} [Fintype α] (p q : PMF α) :
    pmfTvDist p q =
      Finset.univ.sup' Finset.univ_nonempty
        (fun A : Finset α ↦ |∑ x ∈ A, ((p x).toReal - (q x).toReal)|) :=
  tvDistVec_eq_sup' (p.sum_toReal_eq_one.trans q.sum_toReal_eq_one.symm)

lemma abs_sum_sub_le_pmfTvDist {α : Type*} [Fintype α] (p q : PMF α) (A : Finset α) :
    |∑ x ∈ A, ((p x).toReal - (q x).toReal)| ≤ pmfTvDist p q :=
  abs_sum_sub_le_tvDistVec (p.sum_toReal_eq_one.trans q.sum_toReal_eq_one.symm) A

/-- Expectation difference bound via `pmfTvDist` and global oscillation $\Delta$ of $f$:
$|\mathbb{E}_p[f] - \mathbb{E}_q[f]| \le \Delta \, \mathrm{TV}(p, q)$. -/
theorem abs_expect_sub_le_pmfTvDist_of_osc {α : Type*} [Fintype α] (p q : PMF α)
    {f : α → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hf : ∀ x y : α, |f x - f y| ≤ Δ) :
    |∑ x : α, (p x).toReal * f x - ∑ x : α, (q x).toReal * f x| ≤ Δ * pmfTvDist p q := by
  classical
  set d := pmfTvDist p q
  rcases eq_or_lt_of_le (pmfTvDist_nonneg p q) with hd0 | hdpos
  · have hzero : (fun x ↦ (p x).toReal) = (fun x ↦ (q x).toReal) :=
      tvDistVec_eq_zero_iff.mp hd0.symm
    have heq : ∀ x : α, (p x).toReal = (q x).toReal := fun x ↦ congr_fun hzero x
    simp_rw [heq, sub_self, abs_zero]
    exact mul_nonneg hΔ (pmfTvDist_nonneg p q)
  · set P : Finset α := Finset.univ.filter (fun x ↦ (q x).toReal ≤ (p x).toReal)
    have hPsum : ∑ x ∈ P, ((p x).toReal - (q x).toReal) = d := by
      have htv := pmfTvDist_eq_sum_max_sub_zero p q
      change d = ∑ x : α, max ((p x).toReal - (q x).toReal) 0 at htv
      rw [htv, ← Finset.sum_add_sum_compl P (fun x ↦ max ((p x).toReal - (q x).toReal) 0)]
      have hP : ∑ x ∈ P, max ((p x).toReal - (q x).toReal) 0 =
          ∑ x ∈ P, ((p x).toReal - (q x).toReal) :=
        Finset.sum_congr rfl fun x hx ↦
          max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
      have hPc : ∑ x ∈ Pᶜ, max ((p x).toReal - (q x).toReal) 0 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ max_eq_right (by
          have := (Finset.mem_filter.not.mp (Finset.mem_compl.mp hx))
          simp only [Finset.mem_univ, true_and, not_le] at this
          exact (sub_nonpos.mpr this.le))
      rw [hP, hPc, add_zero]
    have hzero : ∑ x : α, ((p x).toReal - (q x).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, p.sum_toReal_eq_one, q.sum_toReal_eq_one, sub_self]
    have hPcsum : ∑ y ∈ Pᶜ, ((q y).toReal - (p y).toReal) = d := by
      have hsplit := Finset.sum_add_sum_compl P (fun x ↦ (p x).toReal - (q x).toReal)
      rw [hzero, hPsum] at hsplit
      have hneg : ∑ y ∈ Pᶜ, ((q y).toReal - (p y).toReal) =
          -∑ y ∈ Pᶜ, ((p y).toReal - (q y).toReal) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      linarith
    have hdiff : ∑ x : α, (p x).toReal * f x - ∑ x : α, (q x).toReal * f x =
        ∑ x ∈ P, ((p x).toReal - (q x).toReal) * f x -
          ∑ y ∈ Pᶜ, ((q y).toReal - (p y).toReal) * f y := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      rw [← Finset.sum_add_sum_compl P (fun x ↦ ((p x).toReal - (q x).toReal) * f x)]
      have hneg : ∑ y ∈ Pᶜ, ((p y).toReal - (q y).toReal) * f y =
          -∑ y ∈ Pᶜ, ((q y).toReal - (p y).toReal) * f y := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      linarith
    have hmul : d * (∑ x : α, (p x).toReal * f x - ∑ x : α, (q x).toReal * f x) =
        ∑ x ∈ P, ∑ y ∈ Pᶜ,
          ((p x).toReal - (q x).toReal) * ((q y).toReal - (p y).toReal) * (f x - f y) := by
      rw [hdiff, mul_sub]
      have h1 : d * ∑ x ∈ P, ((p x).toReal - (q x).toReal) * f x =
          ∑ x ∈ P, ∑ y ∈ Pᶜ,
            ((p x).toReal - (q x).toReal) * ((q y).toReal - (p y).toReal) * f x := by
        rw [← hPcsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      have h2 : d * ∑ y ∈ Pᶜ, ((q y).toReal - (p y).toReal) * f y =
          ∑ x ∈ P, ∑ y ∈ Pᶜ,
            ((p x).toReal - (q x).toReal) * ((q y).toReal - (p y).toReal) * f y := by
        rw [← hPsum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have habs : d * |∑ x : α, (p x).toReal * f x - ∑ x : α, (q x).toReal * f x| ≤
        (Δ * d) * d := by
      calc d * |∑ x : α, (p x).toReal * f x - ∑ x : α, (q x).toReal * f x|
          = |d * (∑ x : α, (p x).toReal * f x - ∑ x : α, (q x).toReal * f x)| := by
            rw [abs_mul, abs_of_pos hdpos]
        _ = |∑ x ∈ P, ∑ y ∈ Pᶜ,
              ((p x).toReal - (q x).toReal) * ((q y).toReal - (p y).toReal) * (f x - f y)| := by
            rw [hmul]
        _ ≤ ∑ x ∈ P, |∑ y ∈ Pᶜ,
              ((p x).toReal - (q x).toReal) * ((q y).toReal - (p y).toReal) * (f x - f y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ P, ∑ y ∈ Pᶜ,
              |((p x).toReal - (q x).toReal) * ((q y).toReal - (p y).toReal) * (f x - f y)| :=
            Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ P, ∑ y ∈ Pᶜ,
              ((p x).toReal - (q x).toReal) * ((q y).toReal - (p y).toReal) * Δ := by
            refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
            have hpx : 0 ≤ (p x).toReal - (q x).toReal :=
              sub_nonneg.mpr (Finset.mem_filter.mp hx).2
            have hqy : 0 ≤ (q y).toReal - (p y).toReal := by
              have := Finset.mem_filter.not.mp (Finset.mem_compl.mp hy)
              simp only [Finset.mem_univ, true_and, not_le] at this
              exact sub_nonneg.mpr this.le
            rw [abs_mul, abs_mul, abs_of_nonneg hpx, abs_of_nonneg hqy]
            exact mul_le_mul_of_nonneg_left (hf x y) (mul_nonneg hpx hqy)
        _ = ∑ x ∈ P, (((p x).toReal - (q x).toReal) *
              ∑ y ∈ Pᶜ, ((q y).toReal - (p y).toReal)) * Δ := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (Δ * d) * d := by
            simp_rw [hPcsum, ← Finset.sum_mul, hPsum]
            ring
    exact le_of_mul_le_mul_right (by simpa [mul_comm d] using habs) hdpos

/-- Expectation difference bound for functions bounded in `[0, B]`:
$|\mathbb{E}_p[f] - \mathbb{E}_q[f]| \le B \, \mathrm{TV}(p, q)$. -/
lemma abs_expect_sub_le_pmfTvDist_of_nonneg_le {α : Type*} [Fintype α] (p q : PMF α)
    {f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) :
    |∑ x : α, (p x).toReal * f x - ∑ x : α, (q x).toReal * f x| ≤ B * pmfTvDist p q :=
  abs_expect_sub_le_pmfTvDist_of_osc p q hB fun x y ↦
    abs_le.mpr ⟨by linarith [hf0 x, hfB y], by linarith [hf0 y, hfB x]⟩

/-- Pushforward total variation contraction under `PMF.bind`:
$\mathrm{TV}(p \gg\!\!= K, q \gg\!\!= K) \le \mathrm{TV}(p, q)$. -/
lemma pmfTvDist_bind_left_le {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (K : α → PMF β) :
    pmfTvDist (p.bind K) (q.bind K) ≤ pmfTvDist p q := by
  rw [pmfTvDist_def, tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ y : β, |((p.bind K) y).toReal - ((q.bind K) y).toReal|
      = (1 / 2 : ℝ) * ∑ y : β,
          |∑ x : α, ((p x).toReal - (q x).toReal) * (K x y).toReal| := by
        refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
        simp only [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _),
          ENNReal.toReal_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    _ ≤ (1 / 2 : ℝ) * ∑ y : β, ∑ x : α,
          |((p x).toReal - (q x).toReal) * (K x y).toReal| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
          (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ x : α, |(p x).toReal - (q x).toReal| * ∑ y : β, (K x y).toReal := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = pmfTvDist p q := by
        simp_rw [PMF.sum_toReal_eq_one, mul_one, pmfTvDist_def, tvDistVec_apply]

/-- Convexity in the kernel argument of `PMF.bind` total variation distance:
$\mathrm{TV}(p \gg\!\!= K_1, p \gg\!\!= K_2) \le
\mathbb{E}_{x \sim p}[\mathrm{TV}(K_1(x), K_2(x))]$. -/
lemma pmfTvDist_bind_right_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (K₁ K₂ : α → PMF β) :
    pmfTvDist (p.bind K₁) (p.bind K₂) ≤
      ∑ x : α, (p x).toReal * pmfTvDist (K₁ x) (K₂ x) := by
  rw [pmfTvDist_def, tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ y : β, |((p.bind K₁) y).toReal - ((p.bind K₂) y).toReal|
      = (1 / 2 : ℝ) * ∑ y : β,
          |∑ x : α, (p x).toReal * ((K₁ x y).toReal - (K₂ x y).toReal)| := by
        refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
        simp only [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _),
          ENNReal.toReal_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    _ ≤ (1 / 2 : ℝ) * ∑ y : β, ∑ x : α,
          |(p x).toReal * ((K₁ x y).toReal - (K₂ x y).toReal)| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
          (by norm_num)
    _ = ∑ x : α, (p x).toReal * pmfTvDist (K₁ x) (K₂ x) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [pmfTvDist_def, tvDistVec_apply]
        have hsum : ∑ y : β, |(p x).toReal * ((K₁ x y).toReal - (K₂ x y).toReal)| =
            (p x).toReal * ∑ y : β, |(K₁ x y).toReal - (K₂ x y).toReal| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        rw [hsum]
        ring

/-- A distribution $d$ over a finite type $\alpha$ is $\sigma$-regular if
$d(a) \le e^\sigma d(a')$ for all $a, a' \in \alpha$ (which rules out zero probabilities and
ensures $\log(d(a)/d(a')) \le \sigma$). -/
def IsSigmaRegular {α : Type*} (σ : ℝ) (d : PMF α) : Prop :=
  ∀ a a' : α, (d a).toReal ≤ Real.exp σ * (d a').toReal

lemma isSigmaRegular_def {α : Type*} (σ : ℝ) (d : PMF α) :
    IsSigmaRegular σ d = ∀ a a' : α, (d a).toReal ≤ Real.exp σ * (d a').toReal :=
  rfl

lemma IsSigmaRegular.pos {α : Type*} {σ : ℝ} {d : PMF α}
    (hd : IsSigmaRegular σ d) (a : α) : 0 < (d a).toReal := by
  obtain ⟨a₀, ha₀⟩ := PMF.support_nonempty d
  have ha₀_pos : 0 < (d a₀).toReal := ENNReal.toReal_pos ha₀ (d.apply_ne_top a₀)
  have hle := hd a₀ a
  by_contra! h0
  have heq : (d a).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
  rw [heq, mul_zero] at hle
  exact not_lt_of_ge hle ha₀_pos

lemma IsSigmaRegular.sigma_nonneg {α : Type*} {σ : ℝ} {d : PMF α}
    (hd : IsSigmaRegular σ d) : 0 ≤ σ := by
  obtain ⟨a₀, _⟩ := PMF.support_nonempty d
  have hpos := hd.pos a₀
  have hle := hd a₀ a₀
  rw [← one_mul (d a₀).toReal] at hle
  exact Real.one_le_exp_iff.mp (by nlinarith [Real.exp_pos σ])

lemma IsSigmaRegular.mono {α : Type*} {σ σ' : ℝ} {d : PMF α} (h : σ ≤ σ')
    (hd : IsSigmaRegular σ d) : IsSigmaRegular σ' d := fun a a' ↦
  (hd a a').trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) ENNReal.toReal_nonneg)

/-- Uniform positivity lower bound for $\sigma$-regular distributions:
$d(a) \ge \frac{1}{|\alpha| e^\sigma}$. -/
lemma IsSigmaRegular.ge_inv_card_mul_exp {α : Type*} [Fintype α] {σ : ℝ} {d : PMF α}
    (hd : IsSigmaRegular σ d) (a : α) :
    ((Fintype.card α : ℝ) * Real.exp σ)⁻¹ ≤ (d a).toReal := by
  have : Nonempty α := d.isProbDist_toProbDist.nonempty
  have hsum : (1 : ℝ) ≤ (Fintype.card α : ℝ) * (Real.exp σ * (d a).toReal) := by
    calc (1 : ℝ) = ∑ b : α, (d b).toReal := d.sum_toReal_eq_one.symm
      _ ≤ ∑ _b : α, Real.exp σ * (d a).toReal := Finset.sum_le_sum fun b _ ↦ hd b a
      _ = (Fintype.card α : ℝ) * (Real.exp σ * (d a).toReal) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hden : 0 < (Fintype.card α : ℝ) * Real.exp σ :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Real.exp_pos σ)
  rw [inv_le_iff_one_le_mul₀ hden]
  linarith

lemma IsSigmaRegular.abs_log_sub_log_le {α : Type*} {σ : ℝ} {d : PMF α}
    (hd : IsSigmaRegular σ d) (a a' : α) :
    |Real.log (d a).toReal - Real.log (d a').toReal| ≤ σ := by
  have h1 : Real.log (d a).toReal - Real.log (d a').toReal ≤ σ := by
    have hlog := Real.log_le_log (hd.pos a) (hd a a')
    rw [Real.log_mul (Real.exp_ne_zero σ) (hd.pos a').ne', Real.log_exp] at hlog
    linarith
  have h2 : Real.log (d a').toReal - Real.log (d a).toReal ≤ σ := by
    have hlog := Real.log_le_log (hd.pos a') (hd a' a)
    rw [Real.log_mul (Real.exp_ne_zero σ) (hd.pos a).ne', Real.log_exp] at hlog
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma isSigmaRegular_uniformFintype {α : Type*} [Fintype α] [Nonempty α] {σ : ℝ}
    (hσ : 0 ≤ σ) : IsSigmaRegular σ (PMF.uniformFintype α) := fun a a' ↦ by
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp hσ)

/-- Lipschitz continuity of Shannon entropy on $\sigma$-regular distributions
(`lem:entropy_lipschitz`): $|H(d) - H(d')| \le \sigma \, \mathrm{TV}(d, d')$. -/
theorem entropy_lipschitz {α : Type*} [Fintype α] {σ : ℝ} {d d' : PMF α}
    (hd : IsSigmaRegular σ d) (hd' : IsSigmaRegular σ d') :
    |pmfShannonEntropyReal d - pmfShannonEntropyReal d'| ≤ σ * pmfTvDist d d' := by
  have hhalf : ∀ p q : PMF α, IsSigmaRegular σ p → IsSigmaRegular σ q →
      pmfShannonEntropyReal q - pmfShannonEntropyReal p ≤ σ * pmfTvDist p q := by
    intro p q hp hq
    have hkl : ∑ x : α, (q x).toReal * Real.log (p x).toReal ≤
        ∑ x : α, (q x).toReal * Real.log (q x).toReal := by
      have hterm : ∀ x : α,
          (q x).toReal * Real.log (p x).toReal - (q x).toReal * Real.log (q x).toReal ≤
            (p x).toReal - (q x).toReal := fun x ↦ by
        have hpos_div : 0 < (p x).toReal / (q x).toReal := div_pos (hp.pos x) (hq.pos x)
        have hlog := Real.log_le_sub_one_of_pos hpos_div
        rw [Real.log_div (hp.pos x).ne' (hq.pos x).ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (hq.pos x).le
        have hcanc : (q x).toReal * ((p x).toReal / (q x).toReal - 1) =
            (p x).toReal - (q x).toReal := by
          field_simp [(hq.pos x).ne']
        linarith
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, p.sum_toReal_eq_one,
        q.sum_toReal_eq_one, sub_self] at hsum
      linarith
    have hdiff_le : pmfShannonEntropyReal q - pmfShannonEntropyReal p ≤
        ∑ x : α, (q x).toReal * (-Real.log (p x).toReal) -
          ∑ x : α, (p x).toReal * (-Real.log (p x).toReal) := by
      rw [← sum_neg_toReal_mul_log_eq_shannon q, ← sum_neg_toReal_mul_log_eq_shannon p]
      simp_rw [neg_mul, mul_neg, Finset.sum_neg_distrib]
      linarith
    have hosc := abs_expect_sub_le_pmfTvDist_of_osc q p hp.sigma_nonneg
      (f := fun x ↦ -Real.log (p x).toReal) fun x y ↦ by
        rw [show -Real.log (p x).toReal - -Real.log (p y).toReal =
          Real.log (p y).toReal - Real.log (p x).toReal by ring]
        exact hp.abs_log_sub_log_le y x
    rw [pmfTvDist_comm q p] at hosc
    exact hdiff_le.trans ((le_abs_self _).trans hosc)
  have h1 := hhalf d d' hd hd'
  have h2 := hhalf d' d hd' hd
  rw [pmfTvDist_comm d' d] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def hybridPMF {V : Type*} [Fintype V] [DecidableEq V] {Z : V → Type*}
    [∀ i, Fintype (Z i)] (p q : ∀ i : V, PMF (Z i)) (Γ : Finset V) : PMF (∀ i : V, Z i) :=
  prodPMF (fun i ↦ if i ∈ Γ then p i else q i)

private lemma hybridPMF_cons_diff {V : Type*} [Fintype V] [DecidableEq V] {Z : V → Type*}
    [∀ i, Fintype (Z i)] (p q : ∀ i : V, PMF (Z i)) {Γ : Finset V} {i : V} (hi : i ∉ Γ)
    (f : (∀ j : V, Z j) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ z z' : ∀ j : V, Z j, (∀ k, k ≠ i → z k = z' k) → |f z - f z'| ≤ δ) :
    |∑ z : ∀ j, Z j, (hybridPMF p q (Finset.cons i Γ hi) z).toReal * f z -
        ∑ z : ∀ j, Z j, (hybridPMF p q Γ z).toReal * f z| ≤
      pmfTvDist (p i) (q i) * δ := by
  let F : ∀ j : V, Z j → ℝ := fun j ↦ ((if j ∈ Γ then p j else q j).toProbDist)
  have hF_prob : ∀ j, IsProbDist (F j) := fun j ↦ PMF.isProbDist_toProbDist _
  have hcons : ∀ zi : Z i, ∀ zo : OtherTypes Z i,
      (hybridPMF p q (Finset.cons i Γ hi) (extendProfile i zi zo)).toReal =
        (p i zi).toReal * otherTypeDist F i zo := by
    intro zi zo
    rw [hybridPMF, toReal_prodPMF_apply]
    have hprod : (∏ j : V, ((if j ∈ Finset.cons i Γ hi then p j else q j)
          (extendProfile i zi zo j)).toReal) =
        prodTypeDist (fun j ↦ (if j ∈ Finset.cons i Γ hi then p j else q j).toProbDist)
          (extendProfile i zi zo) := by
      simp [prodTypeDist_apply, PMF.toProbDist_apply]
    rw [hprod, prodTypeDist_extendProfile]
    simp only [Finset.mem_cons, true_or, ↓reduceIte, PMF.toProbDist_apply]
    congr 1
    simp only [otherTypeDist_apply, F, PMF.toProbDist_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [j.2]
  have hbase : ∀ zi : Z i, ∀ zo : OtherTypes Z i,
      (hybridPMF p q Γ (extendProfile i zi zo)).toReal =
        (q i zi).toReal * otherTypeDist F i zo := by
    intro zi zo
    rw [hybridPMF, toReal_prodPMF_apply]
    have hprod : (∏ j : V, ((if j ∈ Γ then p j else q j)
          (extendProfile i zi zo j)).toReal) =
        prodTypeDist F (extendProfile i zi zo) := by
      simp [prodTypeDist_apply, F, PMF.toProbDist_apply]
    rw [hprod, prodTypeDist_extendProfile]
    simp [F, hi, PMF.toProbDist_apply]
  rw [sum_typeProfile_eq_sum_otherTypes i
      (fun z ↦ (hybridPMF p q (Finset.cons i Γ hi) z).toReal * f z),
    sum_typeProfile_eq_sum_otherTypes i (fun z ↦ (hybridPMF p q Γ z).toReal * f z)]
  simp_rw [hcons, hbase]
  rw [Finset.sum_comm,
    Finset.sum_comm (f := fun zi zo ↦ (q i zi).toReal * otherTypeDist F i zo * _),
    ← Finset.sum_sub_distrib]
  calc |∑ zo : OtherTypes Z i,
          (∑ zi : Z i, (p i zi).toReal * otherTypeDist F i zo * f (extendProfile i zi zo) -
           ∑ zi : Z i, (q i zi).toReal * otherTypeDist F i zo * f (extendProfile i zi zo))|
      ≤ ∑ zo : OtherTypes Z i,
          |∑ zi : Z i, (p i zi).toReal * otherTypeDist F i zo * f (extendProfile i zi zo) -
           ∑ zi : Z i, (q i zi).toReal * otherTypeDist F i zo * f (extendProfile i zi zo)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ zo : OtherTypes Z i, otherTypeDist F i zo *
          |∑ zi : Z i, (p i zi).toReal * f (extendProfile i zi zo) -
           ∑ zi : Z i, (q i zi).toReal * f (extendProfile i zi zo)| := by
        refine Finset.sum_congr rfl fun zo _ ↦ ?_
        have hfact : ∑ zi : Z i,
              (p i zi).toReal * otherTypeDist F i zo * f (extendProfile i zi zo) -
            ∑ zi : Z i,
              (q i zi).toReal * otherTypeDist F i zo * f (extendProfile i zi zo) =
            otherTypeDist F i zo * (∑ zi : Z i, (p i zi).toReal * f (extendProfile i zi zo) -
              ∑ zi : Z i, (q i zi).toReal * f (extendProfile i zi zo)) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hnn := otherTypeDist_nonneg (fun j x ↦ (hF_prob j).nonneg x) i zo
        rw [hfact, abs_mul, abs_of_nonneg hnn]
    _ ≤ ∑ zo : OtherTypes Z i, otherTypeDist F i zo * (δ * pmfTvDist (p i) (q i)) := by
        refine Finset.sum_le_sum fun zo _ ↦ mul_le_mul_of_nonneg_left ?_
          (otherTypeDist_nonneg (fun j x ↦ (hF_prob j).nonneg x) i zo)
        exact abs_expect_sub_le_pmfTvDist_of_osc (p i) (q i) hδ fun zi zi' ↦
          hf _ _ fun k hk ↦ by rw [extendProfile_ne hk, extendProfile_ne hk]
    _ = pmfTvDist (p i) (q i) * δ := by
        rw [← Finset.sum_mul, sum_otherTypeDist hF_prob i, one_mul, mul_comm]

/-- Product distribution expectation difference bound (`lem:diff_dist_f`):
$|\mathbb{E}_{z \sim \prod p_i} f(z) - \mathbb{E}_{z \sim \prod q_i} f(z)| \le
\sum_{i \in V} \mathrm{TV}(p_i, q_i) \delta_i(f)$. -/
theorem pmfTvDist_prodPMF_expect_le {V : Type*} [Fintype V] [DecidableEq V] {Z : V → Type*}
    [∀ i, Fintype (Z i)] (p q : ∀ i : V, PMF (Z i)) (f : (∀ i : V, Z i) → ℝ)
    {δ : V → ℝ} (hδ0 : ∀ i, 0 ≤ δ i)
    (hf : ∀ i : V, ∀ z z' : ∀ j : V, Z j, (∀ k, k ≠ i → z k = z' k) → |f z - f z'| ≤ δ i) :
    |∑ z : ∀ i, Z i, (prodPMF p z).toReal * f z -
        ∑ z : ∀ i, Z i, (prodPMF q z).toReal * f z| ≤
      ∑ i : V, pmfTvDist (p i) (q i) * δ i := by
  have hsub : ∀ Γ : Finset V,
      |∑ z : ∀ i, Z i, (hybridPMF p q Γ z).toReal * f z -
          ∑ z : ∀ i, Z i, (prodPMF q z).toReal * f z| ≤
        ∑ i ∈ Γ, pmfTvDist (p i) (q i) * δ i := by
    intro Γ
    induction Γ using Finset.cons_induction with
    | empty =>
      have heq : hybridPMF p q ∅ = prodPMF q := by
        simp [hybridPMF]
      simp [heq]
    | cons i Γ hi ih =>
      rw [Finset.sum_cons]
      refine (abs_sub_le _ (∑ z : ∀ j, Z j, (hybridPMF p q Γ z).toReal * f z) _).trans ?_
      exact add_le_add (hybridPMF_cons_diff p q hi f (hδ0 i) (hf i)) ih
  have huniv : hybridPMF p q Finset.univ = prodPMF p := by
    simp [hybridPMF]
  simpa [huniv] using hsub Finset.univ

end PMFTVAndRegularity

end Papers.arxiv_2211_17116
