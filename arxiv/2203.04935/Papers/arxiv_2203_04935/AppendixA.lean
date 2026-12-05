module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mirzaei, Shahram ShahbazPanahi,
   Raviraj Adve, Navaneetha Gopal, "Deep Generative Models for Downlink Channel Estimation in
   FDD Massive MIMO Systems", arXiv:2203.04935 (v1), https://arxiv.org/abs/2203.04935, DOI:
   https://doi.org/10.1109/TSP.2022.3163671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Preliminary Lipschitz, Mean, and Trigonometric Inequalities

This module formalizes the preliminary definitions and inequalities of Appendix A (together with
the complex exponential and trigonometric Lipschitz bounds used in Appendix B) of *Deep Generative
Models for Downlink Channel Estimation in FDD Massive MIMO Systems* (`arXiv:2203.04935v1`):

* `IsLipschitzContinuous`: Lipschitz continuity on pseudometric spaces, together with its bridge
  to Mathlib's `LipschitzWith`.
* `lipschitz_comp`: closure of Lipschitz continuity under composition with constant `L₁ * L₂`.
* `not_lip_sum_max_literal` and `not_lip_sum_max_counterexample`: a counterexample refuting the
  literal claim that a finite sum of `Lₙ`-Lipschitz maps is `max_n Lₙ`-Lipschitz, followed by the
  sharp repairs `isLipschitzContinuous_sum` (constant `∑ i ∈ s, L i`) and
  `isLipschitzContinuous_sum_card_mul_max` (constant `(s.card : ℝ) * s.sup' hs L`).
* `not_qm_ge_am_mismatched_denom` and `not_qm_eq_am_mismatched_denom`: counterexamples to
  mismatched denominator `n ≠ N` in `QM_AM_inequality`, followed by the repaired theorems
  `qm_ge_am`, `qm_eq_am_iff`, and `sum_abs_le_sqrt_card_mul_norm` on nonnegative finite families
  with uniform denominator `N`.
* `norm_subvec_le`, `norm_subvec_eq_of_eq`, `norm_subvec_eq_iff`, and
  `norm_finAddEquivProd_sub_le`: the block `L²` norm triangle inequality and its sharp equality
  characterization.
* `norm_cexp_I_mul_sub_le`, `norm_cexp_I_mul_sin_sub_le`, and
  `norm_cos_mul_cexp_I_mul_sin_sub_le`: explicit global Lipschitz estimates for oscillatory phases.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2203_04935

open scoped NNReal

section Lipschitz

/-- A function `f : X → Y` between pseudometric spaces is `L`-Lipschitz continuous when `0 ≤ L`
and `dist (f x₁) (f x₂) ≤ L * dist x₁ x₂` for all `x₁ x₂ : X`. -/
def IsLipschitzContinuous {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (L : ℝ) (f : X → Y) : Prop :=
  0 ≤ L ∧ ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ L * dist x₁ x₂

/-- Characterization of `IsLipschitzContinuous` as nonnegativity of `L` together with the
pairwise distance bound. -/
@[simp, grind =]
theorem isLipschitzContinuous_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (L : ℝ) (f : X → Y) :
    IsLipschitzContinuous L f ↔
      0 ≤ L ∧ ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ L * dist x₁ x₂ :=
  Iff.rfl

/-- Definitional unfolding of `IsLipschitzContinuous`. -/
theorem isLipschitzContinuous_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (L : ℝ) (f : X → Y) :
    IsLipschitzContinuous L f =
      (0 ≤ L ∧ ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ L * dist x₁ x₂) :=
  propext (isLipschitzContinuous_iff L f)

/-- Equivalence between `IsLipschitzContinuous L f` (for `0 ≤ L`) and Mathlib's
`LipschitzWith ⟨L, hL⟩ f`. -/
theorem isLipschitzContinuous_iff_lipschitzWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ} (hL : 0 ≤ L) (f : X → Y) :
    IsLipschitzContinuous L f ↔ LipschitzWith ⟨L, hL⟩ f := by
  let K : ℝ≥0 := ⟨L, hL⟩
  change IsLipschitzContinuous L f ↔ LipschitzWith K f
  rw [isLipschitzContinuous_iff, lipschitzWith_iff_dist_le_mul]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hL, h⟩⟩

/-- Every `LipschitzWith K f` map satisfies `IsLipschitzContinuous (K : ℝ) f`. -/
theorem isLipschitzContinuous_of_lipschitzWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    IsLipschitzContinuous (K : ℝ) f :=
  (isLipschitzContinuous_iff_lipschitzWith K.coe_nonneg f).mpr hf

/-- Composition of an `L₁`-Lipschitz function and an `L₂`-Lipschitz function is
`(L₁ * L₂)`-Lipschitz. -/
theorem lipschitz_comp {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {L₁ L₂ : ℝ} {f₁ : Y → Z} {f₂ : X → Y}
    (h₁ : IsLipschitzContinuous L₁ f₁) (h₂ : IsLipschitzContinuous L₂ f₂) :
    IsLipschitzContinuous (L₁ * L₂) (f₁ ∘ f₂) := by
  rw [isLipschitzContinuous_iff] at h₁ h₂ ⊢
  refine ⟨mul_nonneg h₁.1 h₂.1, fun x₁ x₂ ↦ ?_⟩
  calc
    dist (f₁ (f₂ x₁)) (f₁ (f₂ x₂)) ≤ L₁ * dist (f₂ x₁) (f₂ x₂) := h₁.2 (f₂ x₁) (f₂ x₂)
    _ ≤ L₁ * (L₂ * dist x₁ x₂) := mul_le_mul_of_nonneg_left (h₂.2 x₁ x₂) h₁.1
    _ = L₁ * L₂ * dist x₁ x₂ := (mul_assoc L₁ L₂ (dist x₁ x₂)).symm

/-- Concrete counterexample showing that the sum of two `1`-Lipschitz functions on `ℝ` fails to be
`max`-Lipschitz (`1`-Lipschitz), since `x ↦ x + x` has Lipschitz constant `2`. -/
theorem not_lip_sum_max_counterexample :
    (∀ _n : Fin 2, IsLipschitzContinuous (1 : ℝ) (fun x : ℝ ↦ x)) ∧
      ¬ IsLipschitzContinuous
          (Finset.sup' (Finset.univ : Finset (Fin 2)) ⟨0, by simp⟩ (fun _ ↦ (1 : ℝ)))
          (fun x : ℝ ↦ ∑ _n : Fin 2, x) := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [isLipschitzContinuous_iff]
    exact ⟨zero_le_one, fun x₁ x₂ ↦ by rw [one_mul]⟩
  · intro h
    rw [isLipschitzContinuous_iff] at h
    have h01 := h.2 0 1
    have hsup :
        Finset.sup' (Finset.univ : Finset (Fin 2)) ⟨0, by simp⟩ (fun _ ↦ (1 : ℝ)) = 1 :=
      Finset.sup'_const _ 1
    rw [hsup, one_mul] at h01
    norm_num [Real.dist_eq] at h01

/-- Refutation of the literal max-Lipschitz claim for finite sums of Lipschitz functions. -/
theorem not_lip_sum_max_literal :
    ¬ ∀ (N : ℕ) [NeZero N] (f : Fin N → ℝ → ℝ) (L : Fin N → ℝ),
      (∀ n, IsLipschitzContinuous (L n) (f n)) →
        IsLipschitzContinuous
          (Finset.sup' Finset.univ ⟨0, by simp⟩ L) (fun x ↦ ∑ n, f n x) := by
  intro h
  have h2 := h 2 (fun _ x ↦ x) (fun _ ↦ 1) not_lip_sum_max_counterexample.1
  exact not_lip_sum_max_counterexample.2 h2

/-- A finite sum of `L i`-Lipschitz functions into a seminormed additive commutative group is
`(∑ i ∈ s, L i)`-Lipschitz. -/
theorem isLipschitzContinuous_sum {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → X → E) (L : ι → ℝ)
    (hf : ∀ i ∈ s, IsLipschitzContinuous (L i) (f i)) :
    IsLipschitzContinuous (∑ i ∈ s, L i) (fun x ↦ ∑ i ∈ s, f i x) := by
  rw [isLipschitzContinuous_iff]
  have hnonneg : 0 ≤ ∑ i ∈ s, L i :=
    Finset.sum_nonneg fun i hi ↦ ((isLipschitzContinuous_iff _ _).mp (hf i hi)).1
  refine ⟨hnonneg, fun x₁ x₂ ↦ ?_⟩
  calc
    dist (∑ i ∈ s, f i x₁) (∑ i ∈ s, f i x₂)
        = ‖∑ i ∈ s, f i x₁ - ∑ i ∈ s, f i x₂‖ := dist_eq_norm _ _
    _ = ‖∑ i ∈ s, (f i x₁ - f i x₂)‖ := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ s, ‖f i x₁ - f i x₂‖ := norm_sum_le s _
    _ = ∑ i ∈ s, dist (f i x₁) (f i x₂) := by simp_rw [dist_eq_norm]
    _ ≤ ∑ i ∈ s, L i * dist x₁ x₂ := Finset.sum_le_sum fun i hi ↦
        ((isLipschitzContinuous_iff _ _).mp (hf i hi)).2 x₁ x₂
    _ = (∑ i ∈ s, L i) * dist x₁ x₂ := (Finset.sum_mul s L (dist x₁ x₂)).symm

/-- Sharp repair of the finite-sum Lipschitz bound using the maximum constant scaled by the
cardinality of the nonempty index finset `s`. -/
theorem isLipschitzContinuous_sum_card_mul_max {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → X → E) (L : ι → ℝ) (hf : ∀ i ∈ s, IsLipschitzContinuous (L i) (f i)) :
    IsLipschitzContinuous ((s.card : ℝ) * s.sup' hs L) (fun x ↦ ∑ i ∈ s, f i x) := by
  have hsum := (isLipschitzContinuous_iff _ _).mp (isLipschitzContinuous_sum s f L hf)
  have hle : ∑ i ∈ s, L i ≤ (s.card : ℝ) * s.sup' hs L := by
    calc
      ∑ i ∈ s, L i ≤ ∑ _i ∈ s, s.sup' hs L :=
        Finset.sum_le_sum fun i hi ↦ Finset.le_sup' L hi
      _ = (s.card : ℝ) * s.sup' hs L := by
        rw [Finset.sum_const, nsmul_eq_mul]
  rw [isLipschitzContinuous_iff]
  refine ⟨hsum.1.trans hle, fun x₁ x₂ ↦ ?_⟩
  exact (hsum.2 x₁ x₂).trans (mul_le_mul_of_nonneg_right hle dist_nonneg)

end Lipschitz

section Means

/-- Counterexample to the literal mismatched denominator `n ≠ N` in `QM_AM_inequality`
(`ArXiv_FDD_GAN.tex:1250`): for `N = 2`, `n = 1`, and `a = ![1, 1]` (all positive),
`(∑ i, a i) / 1 = 2 > √2 = √((∑ i, a i ^ 2) / 1)`. -/
theorem not_qm_ge_am_mismatched_denom :
    ¬ (∀ (N n : ℕ), 0 < N → 0 < n → ∀ a : Fin N → ℝ, (∀ i, 0 < a i) →
      (∑ i, a i) / (n : ℝ) ≤ Real.sqrt ((∑ i, a i ^ 2) / (n : ℝ))) := by
  intro h
  have hle := h 2 1 (by decide) (by decide) (fun _ ↦ 1) (fun _ ↦ one_pos)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_pow, Nat.cast_ofNat, Nat.cast_one, div_one] at hle
  have hsq : (2 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hle 2
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample showing `a₁ = ⋯ = a_N` does not imply equality in `QM_AM_inequality` when
`n ≠ N` (`ArXiv_FDD_GAN.tex:1250–1252`): for `N = 2`, `n = 4`, and `a = ![1, 1]`, all entries are
equal and positive yet `√((1² + 1²) / 4) = √(1/2) ≠ 1/2 = (1 + 1) / 4`. -/
theorem not_qm_eq_am_mismatched_denom :
    ¬ (∀ (N n : ℕ), 0 < N → 0 < n → ∀ a : Fin N → ℝ, (∀ i, 0 < a i) →
      (∀ i j : Fin N, a i = a j) →
      (∑ i, a i) / (n : ℝ) = Real.sqrt ((∑ i, a i ^ 2) / (n : ℝ))) := by
  intro h
  have heq := h 2 4 (by decide) (by decide) (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ _ ↦ rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_pow, Nat.cast_ofNat] at heq
  have hsq : ((2 : ℝ) / 4) ^ 2 = (Real.sqrt (2 / 4)) ^ 2 := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- The quadratic mean dominates the arithmetic mean on nonnegative finite families. -/
theorem qm_ge_am {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i) / N ≤ Real.sqrt ((∑ i, a i ^ 2) / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_nonneg : 0 ≤ (∑ i, a i) / N :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ ha i) hNpos.le
  rw [← Real.sqrt_sq hsum_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (∑ i, a i) ^ 2 ≤ (N : ℝ) * ∑ i, a i ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := a)
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]
  calc
    (∑ i, a i) ^ 2 * N ≤ ((N : ℝ) * ∑ i, a i ^ 2) * N :=
      mul_le_mul_of_nonneg_right hsq hNpos.le
    _ = (∑ i, a i ^ 2) * (N : ℝ) ^ 2 := by ring

/-- For a nonnegative finite family of positive length, equality in the quadratic–arithmetic mean
inequality holds if and only if all entries are equal. -/
theorem qm_eq_am_iff {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i) / N = Real.sqrt ((∑ i, a i ^ 2) / N) ↔ ∀ i j : Fin N, a i = a j := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  constructor
  · intro heq
    have hsq : ((∑ i, a i) / N) ^ 2 = (∑ i, a i ^ 2) / N := by
      have hnonneg : 0 ≤ (∑ i, a i ^ 2) / N :=
        div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)) (Nat.cast_nonneg N)
      rw [heq, Real.sq_sqrt hnonneg]
    have hmul : (∑ i, a i) ^ 2 = N * ∑ i, a i ^ 2 := by
      rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hNne) hNne] at hsq
      have hsq' : (∑ i, a i) ^ 2 * N = (N * ∑ i, a i ^ 2) * N := by
        calc
          (∑ i, a i) ^ 2 * N = (∑ i, a i ^ 2) * N ^ 2 := hsq
          _ = (N * ∑ i, a i ^ 2) * N := by ring
      exact mul_right_cancel₀ hNne hsq'
    have hvar : ∑ i : Fin N, ∑ j : Fin N, (a i - a j) ^ 2 = 0 := by
      calc
        ∑ i : Fin N, ∑ j : Fin N, (a i - a j) ^ 2
            = ∑ i : Fin N, ∑ j : Fin N, (a i ^ 2 - 2 * a i * a j + a j ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = 2 * ((N : ℝ) * ∑ i, a i ^ 2 - (∑ i, a i) ^ 2) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              ring
        _ = 0 := by rw [hmul]; ring
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (a i - a j)] at hvar
    intro i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (a i - a k)).mp
      (hvar i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · intro hall
    let i₀ : Fin N := ⟨0, hN⟩
    have ha_const : ∀ i : Fin N, a i = a i₀ := fun i ↦ hall i i₀
    simp_rw [ha_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hNne, mul_div_cancel_left₀ _ hNne, Real.sqrt_sq (ha i₀)]

/-- The `ℓ¹` norm of a vector in `EuclideanSpace ℝ (Fin N)` is bounded by `√N` times its `ℓ²`
norm. -/
theorem sum_abs_le_sqrt_card_mul_norm {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, |v i| ≤ Real.sqrt N * ‖v‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hqm := qm_ge_am hN (fun i ↦ abs_nonneg (v i))
    have hnorm : Real.sqrt ((∑ i : Fin N, |v i| ^ 2) / N) = ‖v‖ / Real.sqrt N := by
      rw [Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ sq_nonneg |v i|), EuclideanSpace.norm_eq]
      rfl
    rw [hnorm] at hqm
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hmul := mul_le_mul_of_nonneg_right hqm hNpos.le
    rw [div_mul_cancel₀ _ hNpos.ne'] at hmul
    refine hmul.trans_eq ?_
    rw [div_mul_eq_mul_div, div_eq_iff hsqrt_pos.ne', mul_comm (Real.sqrt N) ‖v‖, mul_assoc,
      Real.mul_self_sqrt hNpos.le]

end Means

section BlockNorm

/-- The `L²` norm of a difference of block vectors in `WithLp 2 (E × F)` is at most the sum of
the component norms. -/
theorem norm_subvec_le {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x y : WithLp 2 (E × F)) :
    ‖x - y‖ ≤ ‖x.fst - y.fst‖ + ‖x.snd - y.snd‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  have hmul : 0 ≤ 2 * ‖x.fst - y.fst‖ * ‖x.snd - y.snd‖ := by positivity
  linarith

/-- Equality holds in `norm_subvec_le` when `x = y`. -/
theorem norm_subvec_eq_of_eq {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {x y : WithLp 2 (E × F)} (h : x = y) :
    ‖x - y‖ = ‖x.fst - y.fst‖ + ‖x.snd - y.snd‖ := by
  subst h
  simp

/-- Equality holds in `norm_subvec_le` on normed spaces if and only if at least one component
coincides. -/
theorem norm_subvec_eq_iff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x y : WithLp 2 (E × F)) :
    ‖x - y‖ = ‖x.fst - y.fst‖ + ‖x.snd - y.snd‖ ↔ x.fst = y.fst ∨ x.snd = y.snd := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  constructor
  · intro heq
    have hsq : ‖x.fst - y.fst‖ ^ 2 + ‖x.snd - y.snd‖ ^ 2 =
        (‖x.fst - y.fst‖ + ‖x.snd - y.snd‖) ^ 2 := by
      have h1 := congrArg (· ^ 2) heq
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul : ‖x.fst - y.fst‖ * ‖x.snd - y.snd‖ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left
      exact sub_eq_zero.mp (norm_eq_zero.mp h1)
    · right
      exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  · rintro (h1 | h2)
    · simp [h1]
    · simp [h2]

/-- Block norm triangle inequality for `EuclideanSpace ℝ (Fin (n + m))` decomposed via
`EuclideanSpace.finAddEquivProd`. -/
theorem norm_finAddEquivProd_sub_le {n m : ℕ} (x y : EuclideanSpace ℝ (Fin (n + m))) :
    ‖x - y‖ ≤
      ‖(EuclideanSpace.finAddEquivProd x).1 - (EuclideanSpace.finAddEquivProd y).1‖ +
      ‖(EuclideanSpace.finAddEquivProd x).2 - (EuclideanSpace.finAddEquivProd y).2‖ := by
  let e₁ : EuclideanSpace ℝ (Fin (n + m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := n) (n := m)).symm
  let e₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 _
  have hnorm : ‖x - y‖ = ‖e₂ (e₁ x) - e₂ (e₁ y)‖ := by
    rw [← map_sub e₂ (e₁ x) (e₁ y), ← map_sub e₁ x y, e₂.norm_map, e₁.norm_map]
  have hfst : (e₂ (e₁ x)).fst = (EuclideanSpace.finAddEquivProd x).1 := rfl
  have hsnd : (e₂ (e₁ x)).snd = (EuclideanSpace.finAddEquivProd x).2 := rfl
  have hfst_y : (e₂ (e₁ y)).fst = (EuclideanSpace.finAddEquivProd y).1 := rfl
  have hsnd_y : (e₂ (e₁ y)).snd = (EuclideanSpace.finAddEquivProd y).2 := rfl
  rw [hnorm]
  simpa only [hfst, hsnd, hfst_y, hsnd_y] using norm_subvec_le (e₂ (e₁ x)) (e₂ (e₁ y))

end BlockNorm

section TrigExpBounds

/-- Global Lipschitz bound for `t ↦ exp (i * β * t)` on `ℝ`. -/
theorem norm_cexp_I_mul_sub_le (β t₁ t₂ : ℝ) :
    ‖Complex.exp (Complex.I * ↑(β * t₁)) - Complex.exp (Complex.I * ↑(β * t₂))‖ ≤
      |β| * |t₁ - t₂| := by
  have hfactor : Complex.exp (Complex.I * ↑(β * t₁)) - Complex.exp (Complex.I * ↑(β * t₂)) =
      Complex.exp (Complex.I * ↑(β * t₂)) *
        (Complex.exp (Complex.I * ↑(β * (t₁ - t₂))) - 1) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  calc
    ‖Complex.exp (Complex.I * ↑(β * (t₁ - t₂))) - 1‖
        ≤ ‖β * (t₁ - t₂)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |β| * |t₁ - t₂| := by rw [Real.norm_eq_abs, abs_mul]

/-- Global Lipschitz bound for `θ ↦ exp (i * γ * sin θ)` on `ℝ`. -/
theorem norm_cexp_I_mul_sin_sub_le (γ θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * ↑(γ * Real.sin θ₁)) -
      Complex.exp (Complex.I * ↑(γ * Real.sin θ₂))‖ ≤ |γ| * |θ₁ - θ₂| := by
  calc
    ‖Complex.exp (Complex.I * ↑(γ * Real.sin θ₁)) -
        Complex.exp (Complex.I * ↑(γ * Real.sin θ₂))‖
        ≤ |γ| * |Real.sin θ₁ - Real.sin θ₂| :=
          norm_cexp_I_mul_sub_le γ (Real.sin θ₁) (Real.sin θ₂)
    _ ≤ |γ| * |θ₁ - θ₂| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le θ₁ θ₂) (abs_nonneg γ)

/-- Global Lipschitz bound for `θ ↦ cos θ * exp (i * γ * sin θ)` on `ℝ` with constant
`max |γ| 1`. -/
theorem norm_cos_mul_cexp_I_mul_sin_sub_le (γ θ₁ θ₂ : ℝ) :
    ‖(Real.cos θ₁ : ℂ) * Complex.exp (Complex.I * ↑(γ * Real.sin θ₁)) -
      (Real.cos θ₂ : ℂ) * Complex.exp (Complex.I * ↑(γ * Real.sin θ₂))‖ ≤
      max |γ| 1 * |θ₁ - θ₂| := by
  let f : ℝ → ℂ := fun θ ↦ (Real.cos θ : ℂ) * Complex.exp (Complex.I * ↑(γ * Real.sin θ))
  let f' : ℝ → ℂ := fun θ ↦
    (-(Real.sin θ : ℂ) + Complex.I * ↑(γ * Real.cos θ ^ 2)) *
      Complex.exp (Complex.I * ↑(γ * Real.sin θ))
  have hf : ∀ θ : ℝ, HasDerivAt f (f' θ) θ := fun θ ↦ by
    have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
      simpa using (Real.hasDerivAt_cos θ).ofReal_comp
    have hsin : HasDerivAt (fun t : ℝ ↦ Complex.I * ↑(γ * Real.sin t))
        (Complex.I * ↑(γ * Real.cos θ)) θ := by
      have h1 := ((Real.hasDerivAt_sin θ).const_mul γ).ofReal_comp.const_mul Complex.I
      simpa using h1
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ↑(γ * Real.sin t)))
        (Complex.exp (Complex.I * ↑(γ * Real.sin θ)) * (Complex.I * ↑(γ * Real.cos θ))) θ :=
      hsin.cexp
    have hmul := hcos.mul hexp
    refine hmul.congr_deriv ?_
    dsimp only [f']
    push_cast
    ring
  have hbound : ∀ θ : ℝ, ‖deriv f θ‖ ≤ max |γ| 1 := fun θ ↦ by
    rw [(hf θ).deriv]
    dsimp only [f']
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hM : 0 ≤ max |γ| 1 := le_trans zero_le_one (le_max_right _ _)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hM]
    refine Real.sqrt_le_sqrt ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (-(Real.sin θ : ℂ) + Complex.I * ↑(γ * Real.cos θ ^ 2)).re = -Real.sin θ := by
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him :
        (-(Real.sin θ : ℂ) + Complex.I * ↑(γ * Real.cos θ ^ 2)).im = γ * Real.cos θ ^ 2 := by
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, him]
    have hcos_le : Real.cos θ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
    have hcos4 : Real.cos θ ^ 4 ≤ Real.cos θ ^ 2 := by
      have h1 : Real.cos θ ^ 4 = Real.cos θ ^ 2 * Real.cos θ ^ 2 := by ring
      rw [h1]
      exact mul_le_of_le_one_right (sq_nonneg _) hcos_le
    have hγ : γ ^ 2 ≤ max |γ| 1 ^ 2 := by
      rw [← sq_abs γ]
      exact sq_le_sq' (by linarith [abs_nonneg γ, le_max_left |γ| 1]) (le_max_left _ _)
    have h1 : (1 : ℝ) ≤ max |γ| 1 ^ 2 := by
      nlinarith [le_max_right |γ| 1]
    calc
      (-Real.sin θ) * (-Real.sin θ) + (γ * Real.cos θ ^ 2) * (γ * Real.cos θ ^ 2)
          = Real.sin θ ^ 2 + γ ^ 2 * Real.cos θ ^ 4 := by ring
      _ ≤ max |γ| 1 ^ 2 * Real.sin θ ^ 2 + max |γ| 1 ^ 2 * Real.cos θ ^ 2 :=
          add_le_add (by nlinarith [h1, sq_nonneg (Real.sin θ)])
            (mul_le_mul hγ hcos4 (by positivity) (by positivity))
      _ = max |γ| 1 ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = max |γ| 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun θ _ ↦ (hf θ).differentiableAt) (fun θ _ ↦ hbound θ)
    convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  simpa only [f, Real.norm_eq_abs] using hmv

end TrigExpBounds

end Papers.arxiv_2203_04935
