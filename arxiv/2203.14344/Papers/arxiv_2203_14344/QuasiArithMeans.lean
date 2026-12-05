module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Sitnik, "On generalizations of
   discrete and integral Cauchy-Bunyakovskii inequalities by the method of mean values. Some
   applications", arXiv:2203.14344 (v1), https://arxiv.org/abs/2203.14344. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Basic
public import PaperLib.Analysis.MeanInequalities.GeneralizedMeans.Basic
public import PaperLib.Analysis.MeanInequalities.PowerMean.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Quasi-Arithmetic Means and the Kolmogorov–Nagumo–de Finetti Theorems

This module formalizes Section 2.5.2 ("Квазиарифметические средние") of S. M. Sitnik's paper
`arXiv:2203.14344v1` (`arxivKB.tex`, lines 413–428) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Definition and basic API: `Papers.arxiv_2203_14344.quasiArithMean`,
  `Papers.arxiv_2203_14344.quasiArithMean_def`,
  `Papers.arxiv_2203_14344.quasiArithMean_apply`,
  `Papers.arxiv_2203_14344.quasiArithMean_pos_affine`,
  `Papers.arxiv_2203_14344.apply_quasiArithMean_of_continuous`,
  `Papers.arxiv_2203_14344.quasiArithMean_eq_invFun`.
* Arithmetic and power-mean specializations: `Papers.arxiv_2203_14344.quasiArithMean_id`,
  `Papers.arxiv_2203_14344.quasiArithMean_id_of_sum_eq_one`,
  `Papers.arxiv_2203_14344.quasiArithMean_log_eq_holderMean_zero`,
  `Papers.arxiv_2203_14344.quasiArithMean_rpow_eq_holderMean`,
  `Papers.arxiv_2203_14344.quasiArithMean_neg_rpow_eq_holderMean`,
  `Papers.arxiv_2203_14344.holderMean_const_one_eq_powerMean`,
  `Papers.arxiv_2203_14344.quasiArithMean_log_const_one_eq_powerMean_zero`,
  `Papers.arxiv_2203_14344.quasiArithMean_rpow_const_one_eq_powerMean`,
  `Papers.arxiv_2203_14344.quasiArithMean_neg_rpow_const_one_eq_powerMean`.
* Kolmogorov–Nagumo–de Finetti Theorem 1 (affine equivalence):
  `Papers.arxiv_2203_14344.quasiArithMean_eq_iff_affine`,
  `Papers.arxiv_2203_14344.quasiArithMean_invFun_eq_iff_affine`.
* Kolmogorov–Nagumo–de Finetti Theorem 2 (homogeneity and power means):
  `Papers.arxiv_2203_14344.quasiArithMean_homogeneous_iff_generator`,
  `Papers.arxiv_2203_14344.quasiArithMean_homogeneous_iff_holderMean`,
  `Papers.arxiv_2203_14344.quasiArithMean_homogeneous_imp_powerMean`.
* Positive and negative homogeneity witnesses:
  `Papers.arxiv_2203_14344.quasiArithMean_log_homogeneous`,
  `Papers.arxiv_2203_14344.quasiArithMean_sq_homogeneous`,
  `Papers.arxiv_2203_14344.exp_strictMono_continuous_not_homogeneous`.
-/

namespace Papers.arxiv_2203_14344

public section

open Filter Finset Set PaperLib

/-! ### 1. Quasi-Arithmetic Mean Definition and Basic API -/

/-- Quasi-arithmetic mean with generator `f` on an interval `I` and weights `w`
(Definition 4 of `arXiv:2203.14344v1`, Section 2.5.2). -/
noncomputable def quasiArithMean {I : Set ℝ} [Nonempty I] (f : I → ℝ) {n : ℕ}
    (x : Fin n → I) (w : Fin n → ℝ) : I :=
  Real.weightedGenQuasiArithMean f n x w

theorem quasiArithMean_def {I : Set ℝ} [Nonempty I] (f : I → ℝ) {n : ℕ} :
    (quasiArithMean f (n := n)) = fun x w ↦ Real.weightedGenQuasiArithMean f n x w := by
  rfl

@[simp]
theorem quasiArithMean_apply {I : Set ℝ} [Nonempty I] (f : I → ℝ) {n : ℕ}
    (x : Fin n → I) (w : Fin n → ℝ) :
    quasiArithMean f x w = Real.weightedGenQuasiArithMean f n x w := by
  rfl

/-- Positive affine generator invariance `f ↦ a * f + b` (`0 < a`) for `quasiArithMean`. -/
theorem quasiArithMean_pos_affine {I : Set ℝ} [Nonempty I] (f : I → ℝ) {n : ℕ}
    (x : Fin n → I) {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    quasiArithMean (fun t ↦ a * f t + b) x w = quasiArithMean f x w := by
  simpa only [quasiArithMean_apply] using Real.weightedGenQuasiArithMean_pos_affine f x hw ha b

/-- Evaluation of a continuous strictly increasing generator `f` on `quasiArithMean f x w`. -/
theorem apply_quasiArithMean_of_continuous {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f : I → ℝ} (hf : StrictMono f) (hfc : Continuous f) {n : ℕ} (x : Fin n → I)
    {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) :
    f (quasiArithMean f x w) = (∑ i : Fin n, w i * f (x i)) / ∑ i : Fin n, w i := by
  simpa only [quasiArithMean_apply] using
    Real.apply_weightedGenQuasiArithMean_of_continuous hf hfc x hw

/-- Agreement of `quasiArithMean` with `Function.invFun f` for continuous `StrictMono` `f`. -/
theorem quasiArithMean_eq_invFun {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f : I → ℝ} (hf : StrictMono f) (hfc : Continuous f) {n : ℕ} (x : Fin n → I)
    {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) :
    quasiArithMean f x w =
      Function.invFun f ((∑ i : Fin n, w i * f (x i)) / ∑ i : Fin n, w i) := by
  simpa only [quasiArithMean_apply] using
    Real.weightedGenQuasiArithMean_eq_invFun hf hfc x hw

/-! ### 2. Arithmetic and Power-Mean Specializations -/

private lemma strictMono_log_Ioi :
    StrictMono (fun t : Set.Ioi (0 : ℝ) ↦ Real.log (t : ℝ)) :=
  fun a _ hab ↦ Real.log_lt_log a.2 hab

private lemma continuous_log_Ioi :
    Continuous (fun t : Set.Ioi (0 : ℝ) ↦ Real.log (t : ℝ)) :=
  Real.continuousOn_log.comp_continuous continuous_subtype_val fun t ↦ ne_of_gt t.2

private lemma strictMono_rpow_Ioi {α : ℝ} (hα : 0 < α) :
    StrictMono (fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ) ^ α) :=
  fun a _ hab ↦ Real.rpow_lt_rpow a.2.le hab hα

private lemma continuous_rpow_Ioi (α : ℝ) :
    Continuous (fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ) ^ α) :=
  continuous_subtype_val.rpow_const fun t ↦ Or.inl (ne_of_gt t.2)

private lemma strictMono_neg_rpow_Ioi {α : ℝ} (hα : α < 0) :
    StrictMono (fun t : Set.Ioi (0 : ℝ) ↦ -((t : ℝ) ^ α)) :=
  fun a _ hab ↦ neg_lt_neg (Real.rpow_lt_rpow_of_neg a.2 hab hα)

private lemma continuous_neg_rpow_Ioi (α : ℝ) :
    Continuous (fun t : Set.Ioi (0 : ℝ) ↦ -((t : ℝ) ^ α)) :=
  (continuous_rpow_Ioi α).neg

/-- For `f(t) = t` on an interval `I`, `quasiArithMean` specializes to the weighted arithmetic
mean (`arXiv:2203.14344v1`, Section 2.5.2). -/
theorem quasiArithMean_id {I : Set ℝ} [Nonempty I] [I.OrdConnected] {n : ℕ}
    (x : Fin n → I) {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) :
    (quasiArithMean (fun t : I ↦ (t : ℝ)) x w : ℝ) =
      (∑ i : Fin n, w i * (x i : ℝ)) / ∑ i : Fin n, w i :=
  apply_quasiArithMean_of_continuous (fun _ _ hab ↦ Subtype.coe_lt_coe.mpr hab)
    continuous_subtype_val x hw

/-- Normalized-weight corollary for `f(t) = t`: when `w ≥ 0` and `∑ i, w i = 1`, the
quasi-arithmetic mean equals `∑ i, w i * x i`. -/
theorem quasiArithMean_id_of_sum_eq_one {I : Set ℝ} [Nonempty I] [I.OrdConnected] {n : ℕ}
    (x : Fin n → I) {w : Fin n → ℝ} (hw0 : ∀ i : Fin n, 0 ≤ w i)
    (hw1 : ∑ i : Fin n, w i = 1) :
    (quasiArithMean (fun t : I ↦ (t : ℝ)) x w : ℝ) = ∑ i : Fin n, w i * (x i : ℝ) := by
  have hw : w ∈ Real.weightCone n := Real.mem_weightCone_iff.mpr ⟨hw0, by linarith⟩
  rw [quasiArithMean_id x hw, hw1, div_one]

/-- On `(0, ∞)`, the logarithmic generator `f(t) = log t` yields the weighted geometric mean
`Real.holderMean Finset.univ w x 0`. -/
theorem quasiArithMean_log_eq_holderMean_zero {n : ℕ} (x : Fin n → Set.Ioi (0 : ℝ))
    {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) :
    (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ Real.log (t : ℝ)) x w : ℝ) =
      Real.holderMean Finset.univ w (fun i ↦ (x i : ℝ)) 0 := by
  set m := quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ Real.log (t : ℝ)) x w
  have hm := apply_quasiArithMean_of_continuous strictMono_log_Ioi continuous_log_Ioi x hw
  rw [Real.holderMean_zero, ← hm, Real.exp_log m.2]

/-- On `(0, ∞)`, the power generator `f(t) = t ^ α` (`0 < α`) yields the weighted Hölder mean
`Real.holderMean Finset.univ w x α`. -/
theorem quasiArithMean_rpow_eq_holderMean {n : ℕ} (x : Fin n → Set.Ioi (0 : ℝ))
    {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) {α : ℝ} (hα : 0 < α) :
    (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ) ^ α) x w : ℝ) =
      Real.holderMean Finset.univ w (fun i ↦ (x i : ℝ)) α := by
  set m := quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ) ^ α) x w
  have hm := apply_quasiArithMean_of_continuous (strictMono_rpow_Ioi hα)
    (continuous_rpow_Ioi α) x hw
  rw [Real.holderMean_apply_of_ne_zero _ _ _ hα.ne', ← hm, ← Real.rpow_mul m.2.le,
    mul_one_div_cancel hα.ne', Real.rpow_one]

/-- On `(0, ∞)`, the strictly increasing power generator `f(t) = -(t ^ α)` (`α < 0`) yields
the weighted Hölder mean `Real.holderMean Finset.univ w x α`. -/
theorem quasiArithMean_neg_rpow_eq_holderMean {n : ℕ} (x : Fin n → Set.Ioi (0 : ℝ))
    {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) {α : ℝ} (hα : α < 0) :
    (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ -((t : ℝ) ^ α)) x w : ℝ) =
      Real.holderMean Finset.univ w (fun i ↦ (x i : ℝ)) α := by
  set m := quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ -((t : ℝ) ^ α)) x w
  have hm := apply_quasiArithMean_of_continuous (strictMono_neg_rpow_Ioi hα)
    (continuous_neg_rpow_Ioi α) x hw
  have hpow : (m : ℝ) ^ α = (∑ i : Fin n, w i * (x i : ℝ) ^ α) / ∑ i : Fin n, w i := by
    have hneg : ∑ i : Fin n, w i * -((x i : ℝ) ^ α) = -(∑ i : Fin n, w i * (x i : ℝ) ^ α) := by
      simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hneg, neg_div] at hm
    linarith
  rw [Real.holderMean_apply_of_ne_zero _ _ _ hα.ne, ← hpow, ← Real.rpow_mul m.2.le,
    mul_one_div_cancel hα.ne, Real.rpow_one]

/-- Identification of equal-weights `Real.holderMean` with canonical `Real.powerMean (α : EReal)`
for all positive tuples and all real orders `α : ℝ`. -/
theorem holderMean_const_one_eq_powerMean {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (α : ℝ) :
    Real.holderMean Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) a α =
      Real.powerMean (α : EReal) hn a := by
  by_cases hα : α = 0
  · subst hα
    rw [Real.holderMean_zero, EReal.coe_zero]
    have hlog := Real.log_powerMean_zero hn ha
    have hpos : 0 < Real.powerMean 0 hn a := Real.powerMean_pos 0 hn ha
    have hsum : (∑ i : Fin n, (1 : ℝ) * Real.log (a i)) / ∑ _ : Fin n, (1 : ℝ) =
        (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (a i) := by
      simp [div_eq_inv_mul]
    rw [hsum, ← hlog, Real.exp_log hpos]
  · rw [Real.holderMean_apply_of_ne_zero _ _ _ hα, Real.powerMean_coe_of_pos hα hn ha]
    have hsum : (∑ i : Fin n, (1 : ℝ) * a i ^ α) / ∑ _ : Fin n, (1 : ℝ) =
        (1 / (n : ℝ)) * ∑ i : Fin n, a i ^ α := by
      simp [div_eq_inv_mul]
    rw [hsum]

/-- Equal-weights logarithmic quasi-arithmetic mean equals `Real.powerMean 0`. -/
theorem quasiArithMean_log_const_one_eq_powerMean_zero {n : ℕ} (hn : 0 < n)
    (x : Fin n → Set.Ioi (0 : ℝ)) :
    (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ Real.log (t : ℝ)) x (fun _ ↦ 1) : ℝ) =
      Real.powerMean 0 hn (fun i ↦ (x i : ℝ)) := by
  rw [quasiArithMean_log_eq_holderMean_zero x (Real.const_mem_weightCone hn zero_lt_one),
    ← EReal.coe_zero, holderMean_const_one_eq_powerMean hn (fun i ↦ (x i).2) 0]

/-- Equal-weights `t ^ α` (`0 < α`) quasi-arithmetic mean equals `Real.powerMean (α : EReal)`. -/
theorem quasiArithMean_rpow_const_one_eq_powerMean {n : ℕ} (hn : 0 < n)
    (x : Fin n → Set.Ioi (0 : ℝ)) {α : ℝ} (hα : 0 < α) :
    (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ) ^ α) x (fun _ ↦ 1) : ℝ) =
      Real.powerMean (α : EReal) hn (fun i ↦ (x i : ℝ)) := by
  rw [quasiArithMean_rpow_eq_holderMean x (Real.const_mem_weightCone hn zero_lt_one) hα,
    holderMean_const_one_eq_powerMean hn (fun i ↦ (x i).2) α]

/-- Equal-weights `-(t ^ α)` (`α < 0`) quasi-arithmetic mean equals `Real.powerMean (α : EReal)`.
-/
theorem quasiArithMean_neg_rpow_const_one_eq_powerMean {n : ℕ} (hn : 0 < n)
    (x : Fin n → Set.Ioi (0 : ℝ)) {α : ℝ} (hα : α < 0) :
    (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ -((t : ℝ) ^ α)) x (fun _ ↦ 1) : ℝ) =
      Real.powerMean (α : EReal) hn (fun i ↦ (x i : ℝ)) := by
  rw [quasiArithMean_neg_rpow_eq_holderMean x (Real.const_mem_weightCone hn zero_lt_one) hα,
    holderMean_const_one_eq_powerMean hn (fun i ↦ (x i).2) α]

/-! ### 3. Kolmogorov–Nagumo–de Finetti Theorem 1: Affine Equivalence -/

private lemma two_weight_mem_weightCone {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (![t, 1 - t] : Fin 2 → ℝ) ∈ Real.weightCone 2 := by
  refine Real.mem_weightCone_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [ht0, sub_nonneg.mpr ht1]
  · simp [Fin.sum_univ_two]

private lemma affine_convex_pair_eq {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f g : I → ℝ} (hf : StrictMono f) (hfc : Continuous f)
    (hg : StrictMono g) (hgc : Continuous g)
    (heq : ∀ (n : ℕ) (x : Fin n → I) (w : Fin n → ℝ), w ∈ Real.weightCone n →
      quasiArithMean f x w = quasiArithMean g x w)
    {p q r : I} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hconv : t * f p + (1 - t) * f r = f q) :
    t * g p + (1 - t) * g r = g q := by
  let w : Fin 2 → ℝ := ![t, 1 - t]
  have hw : w ∈ Real.weightCone 2 := two_weight_mem_weightCone ht0 ht1
  have hsum : ∑ i : Fin 2, w i = 1 := by simp [w, Fin.sum_univ_two]
  have hf_mean : f (quasiArithMean f ![p, r] w) = f q := by
    rw [apply_quasiArithMean_of_continuous hf hfc ![p, r] hw, hsum, div_one]
    simpa [w, Fin.sum_univ_two] using hconv
  have hmean_eq : quasiArithMean g ![p, r] w = q := by
    rw [← heq 2 ![p, r] w hw]
    exact hf.injective hf_mean
  have hg_mean := apply_quasiArithMean_of_continuous hg hgc ![p, r] hw
  rw [hmean_eq, hsum, div_one] at hg_mean
  simpa [w, Fin.sum_univ_two] using hg_mean.symm

/-- **Kolmogorov–Nagumo–de Finetti Theorem 1** (`arXiv:2203.14344v1`, Section 2.5.2, Property 1):
two continuous strictly increasing generators on a nontrivial interval define the same
quasi-arithmetic mean if and only if they are related by a positive affine transformation
`g = a * f + b` (`0 < a`). -/
theorem quasiArithMean_eq_iff_affine {I : Set ℝ} [Nonempty I] [I.OrdConnected] [Nontrivial I]
    {f g : I → ℝ} (hf : StrictMono f) (hfc : Continuous f)
    (hg : StrictMono g) (hgc : Continuous g) :
    (∀ (n : ℕ) (x : Fin n → I) (w : Fin n → ℝ), w ∈ Real.weightCone n →
      quasiArithMean f x w = quasiArithMean g x w) ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ x : I, g x = a * f x + b := by
  constructor
  · intro heq
    obtain ⟨u, v, huv⟩ := exists_pair_ne I
    obtain ⟨x₀, x₁, hx⟩ : ∃ x₀ x₁ : I, x₀ < x₁ := by
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨u, v, h⟩
      · exact ⟨v, u, h⟩
    have hf₀₁ : f x₀ < f x₁ := hf hx
    have hg₀₁ : g x₀ < g x₁ := hg hx
    have hfd : f x₁ - f x₀ ≠ 0 := (sub_pos.mpr hf₀₁).ne'
    let a : ℝ := (g x₁ - g x₀) / (f x₁ - f x₀)
    let b : ℝ := g x₀ - a * f x₀
    have ha : 0 < a := div_pos (sub_pos.mpr hg₀₁) (sub_pos.mpr hf₀₁)
    have hgx₀ : g x₀ = a * f x₀ + b := by simp [b]
    have hgx₁ : g x₁ = a * f x₁ + b := by
      simp only [a, b]
      field_simp [hfd]
      ring
    refine ⟨a, b, ha, fun z ↦ ?_⟩
    rcases le_or_gt x₀ z with hx₀z | hzx₀
    · rcases le_or_gt z x₁ with hzx₁ | hx₁z
      · have hfz1 : f z ≤ f x₁ := hf.monotone hzx₁
        let t : ℝ := (f x₁ - f z) / (f x₁ - f x₀)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hfz1) (sub_pos.mpr hf₀₁).le
        have ht1 : t ≤ 1 :=
          (div_le_one (sub_pos.mpr hf₀₁)).mpr (by linarith [hf.monotone hx₀z])
        have hconv : t * f x₀ + (1 - t) * f x₁ = f z := by
          simp only [t]
          field_simp [hfd]
          ring
        have hrel := affine_convex_pair_eq hf hfc hg hgc heq ht0 ht1 hconv
        calc g z = t * g x₀ + (1 - t) * g x₁ := hrel.symm
          _ = t * (a * f x₀ + b) + (1 - t) * (a * f x₁ + b) := by rw [hgx₀, hgx₁]
          _ = a * (t * f x₀ + (1 - t) * f x₁) + b := by ring
          _ = a * f z + b := by rw [hconv]
      · have hfz : f x₁ < f z := hf hx₁z
        have hzd : f z - f x₀ ≠ 0 := (sub_pos.mpr (hf₀₁.trans hfz)).ne'
        let t : ℝ := (f z - f x₁) / (f z - f x₀)
        have ht0 : 0 ≤ t := div_nonneg (sub_pos.mpr hfz).le (sub_pos.mpr (hf₀₁.trans hfz)).le
        have ht_lt : t < 1 := (div_lt_one (sub_pos.mpr (hf₀₁.trans hfz))).mpr (by linarith)
        have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht_lt.ne'
        have hconv : t * f x₀ + (1 - t) * f z = f x₁ := by
          simp only [t]
          field_simp [hzd]
          ring
        have hrel := affine_convex_pair_eq hf hfc hg hgc heq ht0 ht_lt.le hconv
        have hmul : (1 - t) * g z = (1 - t) * (a * f z + b) := by
          calc (1 - t) * g z = g x₁ - t * g x₀ := by linarith
            _ = (a * f x₁ + b) - t * (a * f x₀ + b) := by rw [hgx₀, hgx₁]
            _ = a * (t * f x₀ + (1 - t) * f z) + b - t * (a * f x₀ + b) := by rw [hconv]
            _ = (1 - t) * (a * f z + b) := by ring
        exact mul_left_cancel₀ h1t hmul
    · have hfz : f z < f x₀ := hf hzx₀
      have hzd : f x₁ - f z ≠ 0 := (sub_pos.mpr (hfz.trans hf₀₁)).ne'
      let t : ℝ := (f x₁ - f x₀) / (f x₁ - f z)
      have ht0 : 0 ≤ t := div_nonneg (sub_pos.mpr hf₀₁).le (sub_pos.mpr (hfz.trans hf₀₁)).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr (hfz.trans hf₀₁))).mpr (by linarith)
      have ht_ne : t ≠ 0 := (div_pos (sub_pos.mpr hf₀₁) (sub_pos.mpr (hfz.trans hf₀₁))).ne'
      have hconv : t * f z + (1 - t) * f x₁ = f x₀ := by
        simp only [t]
        field_simp [hzd]
        ring
      have hrel := affine_convex_pair_eq hf hfc hg hgc heq ht0 ht1 hconv
      have hmul : t * g z = t * (a * f z + b) := by
        calc t * g z = g x₀ - (1 - t) * g x₁ := by linarith
          _ = (a * f x₀ + b) - (1 - t) * (a * f x₁ + b) := by rw [hgx₀, hgx₁]
          _ = a * (t * f z + (1 - t) * f x₁) + b - (1 - t) * (a * f x₁ + b) := by rw [hconv]
          _ = t * (a * f z + b) := by ring
      exact mul_left_cancel₀ ht_ne hmul
  · rintro ⟨a, b, ha, haff⟩ n x w hw
    have hg_eq : g = fun t ↦ a * f t + b := funext haff
    rw [hg_eq, quasiArithMean_pos_affine f x hw ha b]

private lemma invFun_weightedAvg_of_strictAnti {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f : I → ℝ} (hf : StrictAnti f) (hfc : Continuous f) {n : ℕ} (x : Fin n → I)
    {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) :
    Function.invFun f ((∑ i : Fin n, w i * f (x i)) / ∑ i : Fin n, w i) =
      quasiArithMean (fun t ↦ -f t) x w := by
  have hu : (∑ i : Fin n, w i * f (x i)) / ∑ i : Fin n, w i ∈ Set.range f :=
    Real.Continuous.convexHull_range_eq_range hfc ▸ Real.weightedAvg_mem_convexHull_range f x hw
  obtain ⟨z, hz⟩ := hu
  have hneg_avg : (∑ i : Fin n, w i * -f (x i)) / ∑ i : Fin n, w i = -f z := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_div, hz]
  rw [quasiArithMean_eq_invFun hf.neg hfc.neg x hw, hneg_avg,
    Function.leftInverse_invFun hf.neg.injective z, ← hz,
    Function.leftInverse_invFun hf.injective z]

/-- Sign-general corollary of Theorem 1 (`arXiv:2203.14344v1`, Section 2.5.2, Property 1):
for continuous generators that are strictly monotone (`StrictMono` or `StrictAnti`), the
`Function.invFun` quasi-arithmetic means agree identically if and only if `g = a * f + b` with
`a ≠ 0`. -/
theorem quasiArithMean_invFun_eq_iff_affine {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    [Nontrivial I] {f g : I → ℝ} (hf : StrictMono f ∨ StrictAnti f) (hfc : Continuous f)
    (hg : StrictMono g ∨ StrictAnti g) (hgc : Continuous g) :
    (∀ (n : ℕ) (x : Fin n → I) (w : Fin n → ℝ), w ∈ Real.weightCone n →
      Function.invFun f ((∑ i : Fin n, w i * f (x i)) / ∑ i : Fin n, w i) =
        Function.invFun g ((∑ i : Fin n, w i * g (x i)) / ∑ i : Fin n, w i)) ↔
      ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : I, g x = a * f x + b := by
  constructor
  · intro heq
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · have heq' : ∀ (n : ℕ) (x : Fin n → I) (w : Fin n → ℝ), w ∈ Real.weightCone n →
          quasiArithMean f x w = quasiArithMean g x w := fun n x w hw ↦ by
        rw [quasiArithMean_eq_invFun hf hfc x hw, quasiArithMean_eq_invFun hg hgc x hw]
        exact heq n x w hw
      obtain ⟨a, b, ha, haff⟩ := (quasiArithMean_eq_iff_affine hf hfc hg hgc).mp heq'
      exact ⟨a, b, ha.ne', haff⟩
    · have heq' : ∀ (n : ℕ) (x : Fin n → I) (w : Fin n → ℝ), w ∈ Real.weightCone n →
          quasiArithMean f x w = quasiArithMean (fun t ↦ -g t) x w := fun n x w hw ↦ by
        rw [quasiArithMean_eq_invFun hf hfc x hw, ← invFun_weightedAvg_of_strictAnti hg hgc x hw]
        exact heq n x w hw
      obtain ⟨a, b, ha, haff⟩ := (quasiArithMean_eq_iff_affine hf hfc hg.neg hgc.neg).mp heq'
      exact ⟨-a, -b, neg_ne_zero.mpr ha.ne', fun x ↦ by linarith [haff x]⟩
    · have heq' : ∀ (n : ℕ) (x : Fin n → I) (w : Fin n → ℝ), w ∈ Real.weightCone n →
          quasiArithMean (fun t ↦ -f t) x w = quasiArithMean g x w := fun n x w hw ↦ by
        rw [← invFun_weightedAvg_of_strictAnti hf hfc x hw, quasiArithMean_eq_invFun hg hgc x hw]
        exact heq n x w hw
      obtain ⟨a, b, ha, haff⟩ := (quasiArithMean_eq_iff_affine hf.neg hfc.neg hg hgc).mp heq'
      exact ⟨-a, b, neg_ne_zero.mpr ha.ne', fun x ↦ by linarith [haff x]⟩
    · have heq' : ∀ (n : ℕ) (x : Fin n → I) (w : Fin n → ℝ), w ∈ Real.weightCone n →
          quasiArithMean (fun t ↦ -f t) x w =
            quasiArithMean (fun t ↦ -g t) x w := fun n x w hw ↦ by
        rw [← invFun_weightedAvg_of_strictAnti hf hfc x hw,
          ← invFun_weightedAvg_of_strictAnti hg hgc x hw]
        exact heq n x w hw
      obtain ⟨a, b, ha, haff⟩ :=
        (quasiArithMean_eq_iff_affine hf.neg hfc.neg hg.neg hgc.neg).mp heq'
      exact ⟨a, -b, ha.ne', fun x ↦ by linarith [haff x]⟩
  · rintro ⟨a, b, _, haff⟩ n x w hw
    have hu : (∑ i : Fin n, w i * f (x i)) / ∑ i : Fin n, w i ∈ Set.range f :=
      Real.Continuous.convexHull_range_eq_range hfc ▸ Real.weightedAvg_mem_convexHull_range f x hw
    obtain ⟨z, hz⟩ := hu
    have hw_ne : ∑ i : Fin n, w i ≠ 0 := (Real.mem_weightCone_iff.mp hw).2.ne'
    have hsum_g : (∑ i : Fin n, w i * g (x i)) / ∑ i : Fin n, w i = g z := by
      have hnum : ∑ i : Fin n, w i * g (x i) =
          a * ∑ i : Fin n, w i * f (x i) + (∑ i : Fin n, w i) * b := by
        calc ∑ i : Fin n, w i * g (x i)
            = ∑ i : Fin n, (a * (w i * f (x i)) + w i * b) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [haff (x i)]; ring
          _ = a * ∑ i : Fin n, w i * f (x i) + (∑ i : Fin n, w i) * b := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hnum, add_div, mul_div_assoc, mul_div_cancel_left₀ b hw_ne, ← hz, haff z]
    have hfinj : Function.Injective f := hf.elim StrictMono.injective StrictAnti.injective
    have hginj : Function.Injective g := hg.elim StrictMono.injective StrictAnti.injective
    rw [← hz, hsum_g, Function.leftInverse_invFun hfinj z, Function.leftInverse_invFun hginj z]

/-! ### 4. Kolmogorov–Nagumo–de Finetti Theorem 2: Homogeneity and Power Means -/

private lemma holderMean_smul {n : ℕ} (c : ℝ) (hc : 0 < c) (x : Fin n → Set.Ioi (0 : ℝ))
    {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) (α : ℝ) :
    Real.holderMean Finset.univ w (fun i ↦ c * (x i : ℝ)) α =
      c * Real.holderMean Finset.univ w (fun i ↦ (x i : ℝ)) α := by
  have hw_ne : ∑ i : Fin n, w i ≠ 0 := (Real.mem_weightCone_iff.mp hw).2.ne'
  by_cases hα : α = 0
  · subst hα
    rw [Real.holderMean_zero, Real.holderMean_zero]
    have hsum : (∑ i : Fin n, w i * Real.log (c * (x i : ℝ))) / ∑ i : Fin n, w i =
        Real.log c + (∑ i : Fin n, w i * Real.log (x i : ℝ)) / ∑ i : Fin n, w i := by
      have hnum : ∑ i : Fin n, w i * Real.log (c * (x i : ℝ)) =
          (∑ i : Fin n, w i) * Real.log c + ∑ i : Fin n, w i * Real.log (x i : ℝ) := by
        calc ∑ i : Fin n, w i * Real.log (c * (x i : ℝ))
            = ∑ i : Fin n, (w i * Real.log c + w i * Real.log (x i : ℝ)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Real.log_mul hc.ne' (x i).2.ne', mul_add]
          _ = (∑ i : Fin n, w i) * Real.log c + ∑ i : Fin n, w i * Real.log (x i : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hnum, add_div, mul_div_cancel_left₀ _ hw_ne]
    rw [hsum, Real.exp_add, Real.exp_log hc]
  · rw [Real.holderMean_apply_of_ne_zero _ _ _ hα, Real.holderMean_apply_of_ne_zero _ _ _ hα]
    have hnum : ∑ i : Fin n, w i * (c * (x i : ℝ)) ^ α =
        c ^ α * ∑ i : Fin n, w i * (x i : ℝ) ^ α := by
      calc ∑ i : Fin n, w i * (c * (x i : ℝ)) ^ α
          = ∑ i : Fin n, c ^ α * (w i * (x i : ℝ) ^ α) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Real.mul_rpow hc.le (x i).2.le]; ring
        _ = c ^ α * ∑ i : Fin n, w i * (x i : ℝ) ^ α := by rw [← Finset.mul_sum]
    have hnonneg : 0 ≤ (∑ i : Fin n, w i * (x i : ℝ) ^ α) / ∑ i : Fin n, w i :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hw.1 i) (Real.rpow_nonneg (x i).2.le α)) hw.2.le
    rw [hnum, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hc.le α) hnonneg,
      ← Real.rpow_mul hc.le, mul_one_div_cancel hα, Real.rpow_one]

private lemma addMonoidHom_continuous_eq_mul {φ : ℝ → ℝ} (h0 : φ 0 = 0)
    (hadd : ∀ u v : ℝ, φ (u + v) = φ u + φ v) (hc : Continuous φ) (u : ℝ) :
    φ u = u * φ 1 := by
  let L : ℝ →+ ℝ := ⟨⟨φ, h0⟩, hadd⟩
  have h1 : (L.toRealLinearMap hc) (u • (1 : ℝ)) = u • (L.toRealLinearMap hc) 1 :=
    map_smul (L.toRealLinearMap hc) u 1
  simpa [L, AddMonoidHom.coe_toRealLinearMap, smul_eq_mul] using h1

private lemma scale_affine_of_homogeneous {f : Set.Ioi (0 : ℝ) → ℝ}
    (hf : StrictMono f) (hfc : Continuous f)
    (hhom : ∀ (c : ℝ) (hc : 0 < c) (n : ℕ) (x : Fin n → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
      w ∈ Real.weightCone n →
      (quasiArithMean f (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w : ℝ) =
        c * (quasiArithMean f x w : ℝ))
    {c : ℝ} (hc : 0 < c) :
    ∃ A B : ℝ, 0 < A ∧ ∀ x : Set.Ioi (0 : ℝ),
      f ⟨c * (x : ℝ), mul_pos hc x.2⟩ = A * f x + B := by
  have : Nontrivial (Set.Ioi (0 : ℝ)) :=
    ⟨⟨⟨1, zero_lt_one⟩, ⟨2, zero_lt_two⟩, by
      intro h; have hv := congrArg Subtype.val h; norm_num at hv⟩⟩
  let gc : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ f ⟨c * (x : ℝ), mul_pos hc x.2⟩
  have hgc_mono : StrictMono gc := fun a b hab ↦
    hf (Subtype.coe_lt_coe.mp (mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.mpr hab) hc))
  have hgc_cont : Continuous gc := hfc.comp
    (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)
  refine (quasiArithMean_eq_iff_affine hf hfc hgc_mono hgc_cont).mp fun n x w hw ↦ ?_
  have hm_eq : (⟨c * (quasiArithMean f x w : ℝ), mul_pos hc (quasiArithMean f x w).2⟩ :
      Set.Ioi (0 : ℝ)) = quasiArithMean f (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w :=
    Subtype.ext (hhom c hc n x w hw).symm
  have hfg : gc (quasiArithMean f x w) = gc (quasiArithMean gc x w) := by
    calc gc (quasiArithMean f x w)
        = f ⟨c * (quasiArithMean f x w : ℝ), mul_pos hc (quasiArithMean f x w).2⟩ := rfl
      _ = f (quasiArithMean f (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w) := by rw [hm_eq]
      _ = (∑ i : Fin n, w i * gc (x i)) / ∑ i : Fin n, w i :=
          apply_quasiArithMean_of_continuous hf hfc _ hw
      _ = gc (quasiArithMean gc x w) :=
          (apply_quasiArithMean_of_continuous hgc_mono hgc_cont x hw).symm
  exact hgc_mono.injective hfg

private lemma homogeneous_imp_generator_aux {f : Set.Ioi (0 : ℝ) → ℝ}
    (hf : StrictMono f) (hfc : Continuous f)
    (hhom : ∀ (c : ℝ) (hc : 0 < c) (n : ℕ) (x : Fin n → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
      w ∈ Real.weightCone n →
      (quasiArithMean f (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w : ℝ) =
        c * (quasiArithMean f x w : ℝ)) :
    (∃ a b : ℝ, 0 < a ∧ ∀ x : Set.Ioi (0 : ℝ), f x = a * Real.log (x : ℝ) + b) ∨
    (∃ α a b : ℝ, α ≠ 0 ∧ 0 < α * a ∧ ∀ x : Set.Ioi (0 : ℝ), f x = a * (x : ℝ) ^ α + b) := by
  let x₁ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let xe : Set.Ioi (0 : ℝ) := ⟨Real.exp 1, Real.exp_pos 1⟩
  have h1e : x₁ < xe := Subtype.coe_lt_coe.mp (Real.one_lt_exp_iff.mpr zero_lt_one)
  let d : ℝ := f xe - f x₁
  have hd : 0 < d := sub_pos.mpr (hf h1e)
  let ψ : ℝ → ℝ := fun u ↦ (f ⟨Real.exp u, Real.exp_pos u⟩ - f x₁) / d
  have hψ_cont : Continuous ψ :=
    ((hfc.comp (Continuous.subtype_mk Real.continuous_exp Real.exp_pos)).sub
      continuous_const).div_const d
  have hψ_mono : StrictMono ψ := fun u v huv ↦
    div_lt_div_of_pos_right (sub_lt_sub_right
      (hf (Subtype.coe_lt_coe.mp (Real.exp_lt_exp.mpr huv))) _) hd
  have hψ0 : ψ 0 = 0 := by simp [ψ, x₁]
  have hψ1 : ψ 1 = 1 := by simp [ψ, xe, d, div_self hd.ne']
  let α : ℝ → ℝ := fun u ↦ ψ (u + 1) - ψ u
  have hα_pos : ∀ u : ℝ, 0 < α u := fun u ↦ sub_pos.mpr (hψ_mono (lt_add_one u))
  have hα_cont : Continuous α :=
    (hψ_cont.comp (continuous_id.add continuous_const)).sub hψ_cont
  have hψ_add : ∀ u v : ℝ, ψ (u + v) = α u * ψ v + ψ u := by
    intro u
    obtain ⟨A, B, -, hAB⟩ := scale_affine_of_homogeneous hf hfc hhom (Real.exp_pos u)
    have hfun : ∀ v : ℝ, ψ (u + v) = A * ψ v + ψ u := by
      intro v
      have h1 : f ⟨Real.exp (u + v), Real.exp_pos _⟩ =
          A * f ⟨Real.exp v, Real.exp_pos v⟩ + B := by
        simpa [Real.exp_add] using hAB ⟨Real.exp v, Real.exp_pos v⟩
      have h2 : f ⟨Real.exp u, Real.exp_pos u⟩ = A * f x₁ + B := by
        simpa [x₁] using hAB x₁
      simp only [ψ, h1, h2]
      ring
    have hA : A = α u := by
      have h1 := hfun 1
      rw [hψ1, mul_one] at h1
      linarith
    intro v
    rw [← hA, hfun v]
  let k : ℝ := α 1 - 1
  have hα_eq : ∀ u : ℝ, α u = 1 + k * ψ u := fun u ↦ by
    have h1 := hψ_add u 1
    have h2 := hψ_add 1 u
    rw [hψ1, mul_one, add_comm u 1] at h1
    rw [hψ1] at h2
    linarith [show α u = α 1 * ψ u + 1 - ψ u by linarith]
  have hf_of_ψ : ∀ x : Set.Ioi (0 : ℝ), f x = d * ψ (Real.log (x : ℝ)) + f x₁ := fun x ↦ by
    have hx : (⟨Real.exp (Real.log (x : ℝ)), Real.exp_pos _⟩ : Set.Ioi (0 : ℝ)) = x :=
      Subtype.ext (Real.exp_log x.2)
    have hψlog : ψ (Real.log (x : ℝ)) = (f x - f x₁) / d := by simp only [ψ, hx]
    have hmul : d * ψ (Real.log (x : ℝ)) = f x - f x₁ := by
      rw [hψlog, mul_div_cancel₀ _ hd.ne']
    linarith
  by_cases hk : k = 0
  · have hψ_lin : ∀ u : ℝ, ψ u = u := fun u ↦ by
      have h := addMonoidHom_continuous_eq_mul hψ0 (fun r s ↦ by
        rw [hψ_add r s, hα_eq r, hk, zero_mul, add_zero, one_mul, add_comm]) hψ_cont u
      rwa [hψ1, mul_one] at h
    exact Or.inl ⟨d, f x₁, hd, fun x ↦ by rw [hf_of_ψ x, hψ_lin]⟩
  · have hα_mul : ∀ u v : ℝ, α (u + v) = α u * α v := fun u v ↦ by
      rw [hα_eq (u + v), hψ_add u v, hα_eq u, hα_eq v]
      ring
    let η : ℝ → ℝ := fun u ↦ Real.log (α u)
    have hη0 : η 0 = 0 := by simp [η, hα_eq 0, hψ0]
    have hη_add : ∀ u v : ℝ, η (u + v) = η u + η v := fun u v ↦ by
      simp only [η, hα_mul u v, Real.log_mul (hα_pos u).ne' (hα_pos v).ne']
    have hη_cont : Continuous η :=
      Real.continuousOn_log.comp_continuous hα_cont fun u ↦ (hα_pos u).ne'
    let p : ℝ := η 1
    have hp_ne : p ≠ 0 := by
      have hα1_ne : α 1 ≠ 1 := fun h ↦ hk (sub_eq_zero.mpr h)
      exact Real.log_ne_zero_of_pos_of_ne_one (hα_pos 1) hα1_ne
    have hα_exp : ∀ u : ℝ, α u = Real.exp (p * u) := fun u ↦ by
      have h := addMonoidHom_continuous_eq_mul hη0 hη_add hη_cont u
      rw [← Real.exp_log (hα_pos u)]
      change Real.exp (η u) = Real.exp (p * u)
      rw [h, mul_comm]
    have hψ_exp : ∀ u : ℝ, ψ u = (Real.exp (p * u) - 1) / k := fun u ↦ by
      have h := hα_eq u
      rw [hα_exp u] at h
      exact eq_div_of_mul_eq hk (by linarith)
    have hpa : 0 < p * (d / k) := by
      rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
      · have hp_neg : p < 0 := Real.log_neg (hα_pos 1) (by linarith [show k = α 1 - 1 from rfl])
        exact mul_pos_of_neg_of_neg hp_neg (div_neg_of_pos_of_neg hd hk_neg)
      · have hp_pos : 0 < p := Real.log_pos (by linarith [show k = α 1 - 1 from rfl])
        exact mul_pos hp_pos (div_pos hd hk_pos)
    refine Or.inr ⟨p, d / k, f x₁ - d / k, hp_ne, hpa, fun x ↦ ?_⟩
    rw [hf_of_ψ x, hψ_exp (Real.log (x : ℝ))]
    have hrpow : Real.exp (p * Real.log (x : ℝ)) = (x : ℝ) ^ p := by
      rw [Real.rpow_def_of_pos x.2 p, mul_comm]
    rw [hrpow]
    ring

private lemma generator_imp_holderMean_exists {f : Set.Ioi (0 : ℝ) → ℝ}
    (hgen : (∃ a b : ℝ, 0 < a ∧ ∀ x : Set.Ioi (0 : ℝ), f x = a * Real.log (x : ℝ) + b) ∨
      (∃ α a b : ℝ, α ≠ 0 ∧ 0 < α * a ∧ ∀ x : Set.Ioi (0 : ℝ), f x = a * (x : ℝ) ^ α + b)) :
    ∃ α : ℝ, ∀ (n : ℕ) (x : Fin n → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
      w ∈ Real.weightCone n →
      (quasiArithMean f x w : ℝ) = Real.holderMean Finset.univ w (fun i ↦ (x i : ℝ)) α := by
  rcases hgen with ⟨a, b, ha, hf_eq⟩ | ⟨α, a, b, hα_ne, hαa, hf_eq⟩
  · refine ⟨0, fun n x w hw ↦ ?_⟩
    have hf_fun : f = fun t : Set.Ioi (0 : ℝ) ↦ a * Real.log (t : ℝ) + b := funext hf_eq
    rw [hf_fun, quasiArithMean_pos_affine _ x hw ha b, quasiArithMean_log_eq_holderMean_zero x hw]
  · refine ⟨α, fun n x w hw ↦ ?_⟩
    have hf_fun : f = fun t : Set.Ioi (0 : ℝ) ↦ a * (t : ℝ) ^ α + b := funext hf_eq
    rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
    · have ha_neg : a < 0 := by nlinarith
      have hf_fun' : f = fun t : Set.Ioi (0 : ℝ) ↦ (-a) * (-((t : ℝ) ^ α)) + b := by
        ext t; rw [hf_fun]; ring
      rw [hf_fun', quasiArithMean_pos_affine _ x hw (neg_pos.mpr ha_neg) b,
        quasiArithMean_neg_rpow_eq_holderMean x hw hα_neg]
    · have ha_pos : 0 < a := by nlinarith
      rw [hf_fun, quasiArithMean_pos_affine _ x hw ha_pos b,
        quasiArithMean_rpow_eq_holderMean x hw hα_pos]

/-- **Kolmogorov–Nagumo–de Finetti Theorem 2 (generator form)** (`arXiv:2203.14344v1`,
Section 2.5.2, Property 2): a continuous quasi-arithmetic mean on `(0, ∞)` is positively
homogeneous if and only if its generator `f` is positively affine equivalent to `log x` or
`± x ^ α` (`α ≠ 0`). -/
theorem quasiArithMean_homogeneous_iff_generator {f : Set.Ioi (0 : ℝ) → ℝ}
    (hf : StrictMono f) (hfc : Continuous f) :
    (∀ (c : ℝ) (hc : 0 < c) (n : ℕ) (x : Fin n → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
      w ∈ Real.weightCone n →
      (quasiArithMean f (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w : ℝ) =
        c * (quasiArithMean f x w : ℝ)) ↔
      (∃ a b : ℝ, 0 < a ∧ ∀ x : Set.Ioi (0 : ℝ), f x = a * Real.log (x : ℝ) + b) ∨
      (∃ α a b : ℝ, α ≠ 0 ∧ 0 < α * a ∧ ∀ x : Set.Ioi (0 : ℝ), f x = a * (x : ℝ) ^ α + b) := by
  refine ⟨fun hhom ↦ homogeneous_imp_generator_aux hf hfc hhom, fun hgen c hc n x w hw ↦ ?_⟩
  obtain ⟨α, hα⟩ := generator_imp_holderMean_exists hgen
  rw [hα n _ w hw, hα n x w hw, holderMean_smul c hc x hw α]

/-- **Kolmogorov–Nagumo–de Finetti Theorem 2 (Hölder power-mean form)** (`arXiv:2203.14344v1`,
Section 2.5.2, Property 2): a continuous quasi-arithmetic mean on `(0, ∞)` is positively
homogeneous if and only if it coincides with `Real.holderMean Finset.univ w x α` for some real
order `α : ℝ`. -/
theorem quasiArithMean_homogeneous_iff_holderMean {f : Set.Ioi (0 : ℝ) → ℝ}
    (hf : StrictMono f) (hfc : Continuous f) :
    (∀ (c : ℝ) (hc : 0 < c) (n : ℕ) (x : Fin n → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
      w ∈ Real.weightCone n →
      (quasiArithMean f (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w : ℝ) =
        c * (quasiArithMean f x w : ℝ)) ↔
      ∃ α : ℝ, ∀ (n : ℕ) (x : Fin n → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
        w ∈ Real.weightCone n →
        (quasiArithMean f x w : ℝ) = Real.holderMean Finset.univ w (fun i ↦ (x i : ℝ)) α := by
  constructor
  · intro hhom
    exact generator_imp_holderMean_exists
      ((quasiArithMean_homogeneous_iff_generator hf hfc).mp hhom)
  · rintro ⟨α, hα⟩ c hc n x w hw
    rw [hα n _ w hw, hα n x w hw, holderMean_smul c hc x hw α]

/-- Equal-weights corollary of Theorem 2: every positively homogeneous continuous quasi-arithmetic
mean on `(0, ∞)` coincides with canonical `Real.powerMean (α : EReal)` for some `α : ℝ`. -/
theorem quasiArithMean_homogeneous_imp_powerMean {f : Set.Ioi (0 : ℝ) → ℝ}
    (hf : StrictMono f) (hfc : Continuous f)
    (hhom : ∀ (c : ℝ) (hc : 0 < c) (n : ℕ) (x : Fin n → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
      w ∈ Real.weightCone n →
      (quasiArithMean f (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w : ℝ) =
        c * (quasiArithMean f x w : ℝ)) :
    ∃ α : ℝ, ∀ {n : ℕ} (hn : 0 < n) (x : Fin n → Set.Ioi (0 : ℝ)),
      (quasiArithMean f x (fun _ ↦ 1) : ℝ) =
        Real.powerMean (α : EReal) hn (fun i ↦ (x i : ℝ)) := by
  obtain ⟨α, hα⟩ := (quasiArithMean_homogeneous_iff_holderMean hf hfc).mp hhom
  refine ⟨α, fun hn x ↦ ?_⟩
  rw [hα _ x (fun _ ↦ 1) (Real.const_mem_weightCone hn zero_lt_one),
    holderMean_const_one_eq_powerMean hn (fun i ↦ (x i).2) α]

/-! ### 5. Non-Degenerate Positive and Negative Witnesses -/

/-- Positive homogeneity witness: `f(t) = Real.log t` generates a positively homogeneous
quasi-arithmetic mean on `(0, ∞)`. -/
theorem quasiArithMean_log_homogeneous (c : ℝ) (hc : 0 < c) {n : ℕ}
    (x : Fin n → Set.Ioi (0 : ℝ)) {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) :
    (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ Real.log (t : ℝ))
      (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w : ℝ) =
      c * (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ Real.log (t : ℝ)) x w : ℝ) :=
  ((quasiArithMean_homogeneous_iff_generator strictMono_log_Ioi continuous_log_Ioi).mpr
    (Or.inl ⟨1, 0, zero_lt_one, fun t ↦ by ring⟩)) c hc n x w hw

/-- Positive homogeneity witness: `f(t) = t ^ 2` generates a positively homogeneous
quasi-arithmetic mean on `(0, ∞)`. -/
theorem quasiArithMean_sq_homogeneous (c : ℝ) (hc : 0 < c) {n : ℕ}
    (x : Fin n → Set.Ioi (0 : ℝ)) {w : Fin n → ℝ} (hw : w ∈ Real.weightCone n) :
    (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ) ^ (2 : ℝ))
      (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w : ℝ) =
      c * (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ) ^ (2 : ℝ)) x w : ℝ) :=
  ((quasiArithMean_homogeneous_iff_generator (strictMono_rpow_Ioi zero_lt_two)
    (continuous_rpow_Ioi 2)).mpr
    (Or.inr ⟨2, 1, 0, two_ne_zero, by norm_num, fun t ↦ by ring⟩)) c hc n x w hw

/-- Negative homogeneity witness: `f(t) = Real.exp t` is continuous and strictly increasing on
`(0, ∞)`, yet its quasi-arithmetic mean is not positively homogeneous. -/
theorem exp_strictMono_continuous_not_homogeneous :
    StrictMono (fun t : Set.Ioi (0 : ℝ) ↦ Real.exp (t : ℝ)) ∧
    Continuous (fun t : Set.Ioi (0 : ℝ) ↦ Real.exp (t : ℝ)) ∧
    ¬ (∀ (c : ℝ) (hc : 0 < c) (n : ℕ) (x : Fin n → Set.Ioi (0 : ℝ)) (w : Fin n → ℝ),
      w ∈ Real.weightCone n →
      (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ Real.exp (t : ℝ))
        (fun i ↦ ⟨c * (x i : ℝ), mul_pos hc (x i).2⟩) w : ℝ) =
        c * (quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ Real.exp (t : ℝ)) x w : ℝ)) := by
  have hexp_mono : StrictMono (fun t : Set.Ioi (0 : ℝ) ↦ Real.exp (t : ℝ)) :=
    fun _ _ h ↦ Real.exp_lt_exp.mpr h
  have hexp_cont : Continuous (fun t : Set.Ioi (0 : ℝ) ↦ Real.exp (t : ℝ)) :=
    Real.continuous_exp.comp continuous_subtype_val
  refine ⟨hexp_mono, hexp_cont, fun hhom ↦ ?_⟩
  let x : Fin 2 → Set.Ioi (0 : ℝ) := ![⟨1, zero_lt_one⟩, ⟨2, zero_lt_two⟩]
  let w : Fin 2 → ℝ := ![1, 1]
  have hw : w ∈ Real.weightCone 2 := Real.mem_weightCone_iff.mpr ⟨fun i ↦ by
    fin_cases i <;> norm_num [w], by simp [w, Fin.sum_univ_two]⟩
  have h2 := hhom 2 zero_lt_two 2 x w hw
  set m₁ := quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ Real.exp (t : ℝ)) x w
  set m₂ := quasiArithMean (fun t : Set.Ioi (0 : ℝ) ↦ Real.exp (t : ℝ))
    (fun i ↦ ⟨2 * (x i : ℝ), mul_pos zero_lt_two (x i).2⟩) w
  have hm₁ := apply_quasiArithMean_of_continuous hexp_mono hexp_cont x hw
  have hm₂ := apply_quasiArithMean_of_continuous hexp_mono hexp_cont
    (fun i ↦ ⟨2 * (x i : ℝ), mul_pos zero_lt_two (x i).2⟩) hw
  have hm₁_val : Real.exp (m₁ : ℝ) = (Real.exp 1 + Real.exp 2) / 2 := by
    rw [show Real.exp (m₁ : ℝ) = (∑ i : Fin 2, w i * Real.exp (x i : ℝ)) / ∑ i : Fin 2, w i
      from hm₁, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [x, w]; ring
  have hm₂_val : Real.exp (m₂ : ℝ) = (Real.exp 2 + Real.exp 4) / 2 := by
    rw [show Real.exp (m₂ : ℝ) =
      (∑ i : Fin 2, w i * Real.exp (2 * (x i : ℝ))) / ∑ i : Fin 2, w i from hm₂,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [x, w]; norm_num
  have hsq : Real.exp (m₂ : ℝ) = Real.exp (m₁ : ℝ) ^ 2 := by
    rw [show (m₂ : ℝ) = (m₁ : ℝ) + (m₁ : ℝ) by linarith, Real.exp_add, sq]
  rw [hm₂_val, hm₁_val] at hsq
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
  have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add, he2]; ring
  rw [he2, he4] at hsq
  have hzero : Real.exp 1 ^ 2 * (Real.exp 1 - 1) ^ 2 = 0 := by linarith
  have hpos : 0 < Real.exp 1 ^ 2 * (Real.exp 1 - 1) ^ 2 :=
    mul_pos (sq_pos_of_pos (Real.exp_pos 1))
      (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)))
  linarith

end

end Papers.arxiv_2203_14344
