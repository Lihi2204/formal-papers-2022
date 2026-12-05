/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_06395.FiniteVolumeTorus

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Massless Finite-Volume Torus Asymptotics for `arXiv:2210.06395`

Continuation of Section 5 (`\label{fvte}`, L742–796) of Ciolli and Fidaleo (*"Spectral actions
for $q$-particles and their asymptotics"*, `arXiv:2210.06395`):

* One-dimensional identity `\eqref{asdt000}` (`torusMasslessNumber_one_eq`).
* Sharp $O(\beta^{-(d-1)})$ error estimate (`torusMasslessNumber_isBigO_error`) and
  Proposition `\ref{lere}` (`torusMasslessNumber_asymptotic`) via $2^d$-orthant symmetry and
  monotone unit-cube comparison.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Module Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_06395

private lemma coord_le_norm_int {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    |(k i : ℝ)| ≤ ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ := by
  have hsq : |(k i : ℝ)| ^ 2 ≤ ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

private lemma sum_abs_le_mul_norm_int {d : ℕ} (k : Fin d → ℤ) :
    (∑ i : Fin d, |(k i : ℝ)|) ≤ (d : ℝ) * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ := by
  calc
    (∑ i : Fin d, |(k i : ℝ)|) ≤
        ∑ _i : Fin d, ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ :=
      Finset.sum_le_sum fun i _ ↦ coord_le_norm_int k i
    _ = (d : ℝ) * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ := by
      simp [Finset.sum_const, nsmul_eq_mul]

private lemma summable_exp_neg_mul_abs_int {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ ↦ Real.exp (-a * |(k : ℝ)|) := by
  have hnat : Summable fun n : ℕ ↦ Real.exp (-a * (n : ℝ)) := by
    have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-a)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hlt
    refine hgeom.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-a)]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n ↦ ?_, hnat.congr fun n ↦ ?_⟩
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma summable_pi_prod_of_nonneg {f : ℤ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) :
    ∀ d : ℕ, Summable fun k : Fin d → ℤ ↦ ∏ i : Fin d, f (k i) := by
  intro d
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e : (Fin (d + 1) → ℤ) ≃ (ℤ × (Fin d → ℤ)) :=
      { toFun := fun k ↦ (k 0, fun j ↦ k j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    rw [← e.symm.summable_iff]
    have hprod_eq : (fun p : ℤ × (Fin d → ℤ) ↦ ∏ i : Fin (d + 1), f (e.symm p i)) =
        fun p : ℤ × (Fin d → ℤ) ↦ f p.1 * ∏ j : Fin d, f (p.2 j) := by
      ext ⟨x₀, xs⟩
      dsimp only [e]
      rw [Fin.prod_univ_succ]
      simp
    change Summable fun p : ℤ × (Fin d → ℤ) ↦ ∏ i : Fin (d + 1), f (e.symm p i)
    rw [hprod_eq]
    refine summable_of_sum_le (fun _ ↦ mul_nonneg (hf0 _) (Finset.prod_nonneg fun _ _ ↦ hf0 _))
      (c := (∑' x : ℤ, f x) * (∑' xs : Fin d → ℤ, ∏ j : Fin d, f (xs j))) fun s ↦ ?_
    classical
    let s₁ : Finset ℤ := s.image Prod.fst
    let s₂ : Finset (Fin d → ℤ) := s.image Prod.snd
    have hs : s ⊆ s₁ ×ˢ s₂ := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc
      ∑ p ∈ s, f p.1 * ∏ j : Fin d, f (p.2 j)
          ≤ ∑ p ∈ s₁ ×ˢ s₂, f p.1 * ∏ j : Fin d, f (p.2 j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦
              mul_nonneg (hf0 _) (Finset.prod_nonneg fun _ _ ↦ hf0 _)
      _ = (∑ x ∈ s₁, f x) * (∑ xs ∈ s₂, ∏ j : Fin d, f (xs j)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only
            exact (Finset.mul_sum _ _ _).symm
      _ ≤ (∑' x : ℤ, f x) * (∑' xs : Fin d → ℤ, ∏ j : Fin d, f (xs j)) :=
            mul_le_mul (hf.sum_le_tsum s₁ fun _ _ ↦ hf0 _)
              (ih.sum_le_tsum s₂ fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _)
              (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _)
              (tsum_nonneg hf0)

private lemma summable_exp_neg_mul_norm_int (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun k : Fin d → ℤ ↦
      Real.exp (-a * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖) := by
  have hcomp := summable_pi_prod_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (summable_exp_neg_mul_abs_int (div_pos ha (by positivity : (0 : ℝ) < (d : ℝ) + 1))) d
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hcomp
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum_le : (∑ i : Fin d, |(k i : ℝ)|) ≤
      ((d : ℝ) + 1) * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ := by
    refine (sum_abs_le_mul_norm_int k).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hrew : (∑ i : Fin d, -(a / ((d : ℝ) + 1)) * |(k i : ℝ)|) =
      -(a / ((d : ℝ) + 1)) * ∑ i : Fin d, |(k i : ℝ)| := by
    rw [← Finset.mul_sum]
  rw [hrew, neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    a * ∑ i : Fin d, |(k i : ℝ)|
        ≤ a * (((d : ℝ) + 1) * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖) :=
          mul_le_mul_of_nonneg_left hsum_le ha.le
    _ = a * ‖WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))‖ * ((d : ℝ) + 1) := by ring

private lemma planckDist_le_exp_bound_zero {q β z : ℝ} (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β 0 z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ 0, planckDist q β z ε ≤ C * Real.exp (-β * ε) := by
  rcases le_or_gt q 0 with hq | hq
  · exact ⟨z, hz.pos.le, fun _ _ ↦ planckDist_le_boltzmann hz.pos hq⟩
  · have hden : 0 < 1 - z * q * Real.exp (-β * 0) := hz.one_sub_mul_exp_pos hβ le_rfl
    exact ⟨z / (1 - z * q * Real.exp (-β * 0)), div_nonneg hz.pos.le hden.le,
      fun ε hε ↦ planckDist_le_const_mul_boltzmann hz hq hβ hε⟩

/-- Section 5 (`\eqref{asdt000}`, L754): exact split of the $d = 1$ massless torus spectral action
into zero mode plus twice the positive-frequency sum. -/
theorem torusMasslessNumber_one_eq {h c L q β z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    torusMasslessNumber 1 h c L q β z =
      2 * h * ∑' k : ℕ+, planckDist q β z (c * h / L * (k : ℝ)) + h * z / (1 - z * q) := by
  have hs_1 := summable_planckDist_torusMassless 1 hh hc hL hβ hz
  let e1 : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have hnorm_1 : ∀ k : ℤ, torusMasslessEigenvalue h c L (e1 k) = c * h / L * |(k : ℝ)| := by
    intro k
    rw [torusMasslessEigenvalue_def, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hk0 : (e1 k 0 : ℝ) = (k : ℝ) := rfl
    rw [hk0]
    ring
  have hs_int : Summable fun k : ℤ ↦ planckDist q β z (c * h / L * |(k : ℝ)|) := by
    rw [← e1.summable_iff] at hs_1
    refine hs_1.congr fun k ↦ ?_
    change planckDist q β z (torusMasslessEigenvalue h c L (e1 k)) = _
    rw [hnorm_1 k]
  have heven : Function.Even fun k : ℤ ↦ planckDist q β z (c * h / L * |(k : ℝ)|) := fun k ↦ by
    simp
  have hts : (∑' k : Fin 1 → ℤ, planckDist q β z (torusMasslessEigenvalue h c L k)) =
      ∑' k : ℤ, planckDist q β z (c * h / L * |(k : ℝ)|) := by
    rw [← e1.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [hnorm_1 k]
  rw [torusMasslessNumber_def, hts, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hs_int]
  have h0 : planckDist q β z 0 = z / (1 - z * q) := by
    simp only [planckDist_def, mul_zero, Real.exp_zero, mul_one]
    have hden1 : 1 - z * q ≠ 0 := by
      simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using
        (hz.one_sub_mul_exp_pos hβ.le le_rfl).ne'
    have hden2 : z⁻¹ - q ≠ 0 := by
      simpa only [mul_zero, Real.exp_zero, mul_one] using
        (hz.inv_mul_exp_sub_pos hβ.le le_rfl).ne'
    field_simp [hz.pos.ne', hden1, hden2]
  have hpos : ∀ k : ℕ+, planckDist q β z (c * h / L * |((k : ℤ) : ℝ)|) =
      planckDist q β z (c * h / L * (k : ℝ)) := fun k ↦ by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k.1)]
  have hts_pos : (∑' k : ℕ+, planckDist q β z (c * h / L * |((k : ℤ) : ℝ)|)) =
      ∑' k : ℕ+, planckDist q β z (c * h / L * (k : ℝ)) := tsum_congr hpos
  have hzero : c * h / L * |((0 : ℤ) : ℝ)| = 0 := by simp
  rw [hzero, h0, hts_pos, nsmul_eq_mul]
  ring

private lemma antitoneOn_planckDist_radial {q z b : ℝ} (hb : 0 ≤ b)
    (hz : IsAdmissibleActivity q 1 0 z) :
    AntitoneOn (fun r : ℝ ↦ planckDist q 1 z (b * r)) (Ici 0) := by
  intro r₁ hr₁ r₂ _ hr
  dsimp only
  rw [planckDist_def, planckDist_def, one_mul, one_mul]
  have hpos := hz.inv_mul_exp_sub_pos zero_le_one (mul_nonneg hb hr₁)
  rw [one_mul] at hpos
  refine inv_anti₀ hpos ?_
  have hexp : Real.exp (b * r₁) ≤ Real.exp (b * r₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hb)
  have := mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hz.pos).le
  linarith

private lemma integrable_planckDist_linear_radial {d : ℕ} {b q z : ℝ} (hb : 0 < b)
    (hz : IsAdmissibleActivity q 1 0 z) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ planckDist q 1 z (b * ‖p‖)) := by
  obtain ⟨C, _, hC⟩ := planckDist_le_exp_bound_zero zero_le_one hz
  have hint0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖p‖)) := by
    simpa only [neg_mul] using
      TauCeti.integrable_exp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d)) volume hb
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ↦ planckDist q 1 z (b * ‖p‖)) := by
    simp_rw [planckDist_def, one_mul]
    refine Continuous.inv₀ ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_norm))).sub continuous_const) fun p ↦ ?_
    have hp := hz.inv_mul_exp_sub_pos zero_le_one (mul_nonneg hb.le (norm_nonneg p))
    rw [one_mul] at hp
    exact hp.ne'
  refine (hint0.const_mul C).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg
    (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le]
  exact (hC _ (mul_nonneg hb.le (norm_nonneg _))).trans_eq (by congr 2; ring)

private def signFlipIso (d : ℕ) (s : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i : Fin d ↦ if s i then x i else -x i)
  invFun x := WithLp.toLp 2 (fun i : Fin d ↦ if s i then x i else -x i)
  left_inv x := by ext i; dsimp; cases s i <;> simp
  right_inv x := by ext i; dsimp; cases s i <;> simp
  map_add' x y := by ext i; dsimp; by_cases h : s i <;> simp [h]; ring
  map_smul' r x := by ext i; dsimp; by_cases h : s i <;> simp [h]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases s i <;> simp

private lemma volume_coord_eq_zero_null (d : ℕ) (i : Fin d) :
    (volume : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = 0} = 0 := by
  have hcov : {x : Fin d → ℝ | x i = 0} ⊆
      ⋃ n : ℕ, Set.univ.pi fun j : Fin d ↦
        if j = i then {(0 : ℝ)} else Set.Icc (-(n : ℝ)) n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ |x j|)
    refine Set.mem_iUnion.mpr ⟨n, fun j _ ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa using hx
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
      exact abs_le.mp ((Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ j)).trans hn)
  refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
  change (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) _ = 0
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

private lemma integral_posOrthant_eq {d : ℕ} {g : ℝ → ℝ}
    (hg : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ g ‖p‖)) :
    (2 : ℝ) ^ d * ∫ x in (Set.univ.pi fun _ : Fin d ↦ Ioi (0 : ℝ)),
        g ‖WithLp.toLp 2 x‖ =
      ∫ p : EuclideanSpace ℝ (Fin d), g ‖p‖ := by
  let orthant : (Fin d → Bool) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ {p : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, if s i then 0 < p i else p i < 0}
  have hmeas : ∀ s : Fin d → Bool, MeasurableSet (orthant s) := fun s ↦ by
    have heq : orthant s = ⋂ i : Fin d,
        {p : EuclideanSpace ℝ (Fin d) | if s i then 0 < p i else p i < 0} := by
      ext p; simp [orthant]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦ p i :=
      PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
    cases hsi : s i
    · simpa [hsi] using measurableSet_lt hcont.measurable measurable_const
    · simpa [hsi] using measurableSet_lt measurable_const hcont.measurable
  have hdisj : Pairwise (Disjoint on orthant) := by
    intro s₁ s₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨i, _⟩ := Function.ne_iff.mp hne
    have h1 := hp₁ i
    have h2 := hp₂ i
    cases hsi1 : s₁ i <;> cases hsi2 : s₂ i <;> simp_all <;> linarith
  let posO : Set (EuclideanSpace ℝ (Fin d)) := orthant (fun _ ↦ true)
  have hsym : ∀ s : Fin d → Bool, ∫ p in orthant s, g ‖p‖ = ∫ p in posO, g ‖p‖ := fun s ↦ by
    let ρ := signFlipIso d s
    have hpre : ρ ⁻¹' orthant s = posO := by
      ext p
      simp only [Set.mem_preimage, orthant, posO, Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      have hi : ρ p i = if s i then p i else -p i := rfl
      rw [hi]
      cases s i <;> simp
    have hmp : MeasurePreserving ρ := ρ.measurePreserving
    calc
      ∫ p in orthant s, g ‖p‖
          = ∫ p in ρ ⁻¹' orthant s, g ‖ρ p‖ :=
            (hmp.setIntegral_preimage_emb ρ.toHomeomorph.measurableEmbedding
              (fun y ↦ g ‖y‖) (orthant s)).symm
      _ = ∫ p in posO, g ‖p‖ := by
            rw [hpre]
            refine setIntegral_congr_fun (hmeas _) fun p _ ↦ ?_
            rw [ρ.norm_map p]
  have hnull : ∀ i : Fin d,
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
        {p : EuclideanSpace ℝ (Fin d) | p i = 0} = 0 := fun i ↦ by
    have hpre : {p : EuclideanSpace ℝ (Fin d) | p i = 0} =
        WithLp.ofLp ⁻¹' {x : Fin d → ℝ | x i = 0} := rfl
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (NullMeasurableSet.of_null (volume_coord_eq_zero_null d i)), volume_coord_eq_zero_null d i]
  have hunion : (⋃ s ∈ (Finset.univ : Finset (Fin d → Bool)), orthant s) =ᵐ[volume] Set.univ := by
    have hdiff : Set.univ \ ⋃ s ∈ (Finset.univ : Finset (Fin d → Bool)), orthant s ⊆
        ⋃ i : Fin d, {p : EuclideanSpace ℝ (Fin d) | p i = 0} := by
      intro p hp
      rw [Set.mem_sdiff, Set.mem_iUnion₂] at hp
      by_contra hnot
      rw [Set.mem_iUnion] at hnot
      push Not at hnot
      apply hp.2
      refine ⟨fun i ↦ decide (0 < p i), Finset.mem_univ _, fun i ↦ ?_⟩
      rcases lt_trichotomy (p i) 0 with hlt | heq | hgt
      · simp [not_lt.mpr hlt.le, hlt]
      · exact False.elim (hnot i heq)
      · simp [hgt]
    refine MeasureTheory.ae_eq_univ.mpr (measure_mono_null ?_ (measure_iUnion_null hnull))
    simpa [Set.compl_eq_univ_sdiff] using hdiff
  have hbi :
      ∫ p in (⋃ s ∈ (Finset.univ : Finset (Fin d → Bool)), orthant s), g ‖p‖ =
        ∑ s ∈ (Finset.univ : Finset (Fin d → Bool)), ∫ p in orthant s, g ‖p‖ :=
    integral_biUnion_finset Finset.univ (fun s _ ↦ hmeas s)
      (fun s₁ _ s₂ _ hne ↦ hdisj hne) (fun _ _ ↦ hg.integrableOn)
  rw [setIntegral_congr_set hunion, setIntegral_univ] at hbi
  simp_rw [hsym, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hbi
  have hpos_pre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' posO =
      Set.univ.pi fun _ : Fin d ↦ Ioi (0 : ℝ) := by
    ext x
    simp [posO, orthant]
  have hpos_eq : ∫ x in (Set.univ.pi fun _ : Fin d ↦ Ioi (0 : ℝ)), g ‖WithLp.toLp 2 x‖ =
      ∫ p in posO, g ‖p‖ := by
    rw [← hpos_pre]
    exact (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (fun p ↦ g ‖p‖) posO
  rw [hpos_eq, ← hbi]

private lemma integral_radial_solidAngle {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ g ‖p‖)) :
    ∫ p : EuclideanSpace ℝ (Fin d), g ‖p‖ =
      solidAngle d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ 1), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
      simp at h0⟩⟩
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hsph :
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ = solidAngle d := by
    rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, hfin,
      ← solidAngle_eq_two_mul_pi_rpow_div_Gamma hd, ENNReal.toReal_ofReal (solidAngle_pos hd).le]
  have hconst : ∀ r : ℝ,
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          g ‖r • (u : EuclideanSpace ℝ (Fin d))‖
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere = solidAngle d * g |r| := fun r ↦ by
    have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = |r| := fun u ↦ by
      rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    simp_rw [hnorm, integral_const, smul_eq_mul, hsph]
  have hcongr :
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          g ‖r • (u : EuclideanSpace ℝ (Fin d))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      ∫ r in Ioi (0 : ℝ), solidAngle d * (r ^ (d - 1) * g r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hfin, hconst r, abs_of_pos hr, smul_eq_mul]
    ring
  rw [hcongr, integral_const_mul]

private lemma unitBox_norm_le {d : ℕ} (m : Fin d → ℕ) {x : Fin d → ℝ}
    (hx : x ∈ Set.univ.pi fun i : Fin d ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1)) :
    ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ ≤ ‖WithLp.toLp 2 x‖ ∧
      ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 (fun i : Fin d ↦ ((m i + 1 : ℕ) : ℝ))‖ := by
  have hle : ∀ i : Fin d, ((m i : ℝ)) ^ 2 ≤ (x i) ^ 2 ∧
      (x i) ^ 2 ≤ (((m i + 1 : ℕ) : ℝ)) ^ 2 := fun i ↦ by
    obtain ⟨h1, h2⟩ := hx i (Set.mem_univ i)
    have hm0 : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
    have hx0 : 0 < x i := hm0.trans_lt h1
    have h2' : x i ≤ ((m i + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using h2
    exact ⟨pow_le_pow_left₀ hm0 h1.le 2, pow_le_pow_left₀ hx0.le h2' 2⟩
  constructor <;> rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  · exact Finset.sum_le_sum fun i _ ↦ (hle i).1
  · exact Finset.sum_le_sum fun i _ ↦ (hle i).2

private lemma unitBox_disjoint (d : ℕ) :
    Pairwise (Disjoint on
      fun m : Fin d → ℕ ↦ Set.univ.pi fun i : Fin d ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1)) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h1 := hx₁ i (Set.mem_univ i)
  have h2 := hx₂ i (Set.mem_univ i)
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hle : (m₁ i : ℝ) + 1 ≤ m₂ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [h1.2, h2.1]
  · have hle : (m₂ i : ℝ) + 1 ≤ m₁ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [h2.2, h1.1]

private lemma unitBox_iUnion (d : ℕ) :
    (⋃ m : Fin d → ℕ, Set.univ.pi fun i : Fin d ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1)) =
      Set.univ.pi fun _ : Fin d ↦ Ioi (0 : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ_pi, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨m, hm⟩ i
    exact (Nat.cast_nonneg (m i)).trans_lt (hm i).1
  · intro hx
    refine ⟨fun i ↦ Nat.ceil (x i) - 1, fun i ↦ ?_⟩
    have h1 : 1 ≤ Nat.ceil (x i) := Nat.one_le_ceil_iff.mpr (hx i)
    have hlt1 : ((Nat.ceil (x i) - 1 : ℕ) : ℝ) < x i := by
      rw [Nat.cast_sub h1, Nat.cast_one]
      have hceil_lt : (Nat.ceil (x i) : ℝ) < x i + 1 := Nat.ceil_lt_add_one (hx i).le
      linarith
    have hle2 : x i ≤ ((Nat.ceil (x i) - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
      exact Nat.le_ceil (x i)
    exact ⟨hlt1, hle2⟩

private lemma unitBox_volume_lt_top (d : ℕ) (m : Fin d → ℕ) :
    (volume : Measure (Fin d → ℝ))
      (Set.univ.pi fun i : Fin d ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1)) < ⊤ := by
  change (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) _ < ⊤
  rw [Measure.pi_pi]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

private lemma unitBox_volume_real (d : ℕ) (m : Fin d → ℕ) :
    (volume : Measure (Fin d → ℝ)).real
      (Set.univ.pi fun i : Fin d ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1)) = 1 := by
  rw [Measure.real_def]
  change ((Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) _).toReal = 1
  rw [Measure.pi_pi]
  have h1 : ∀ i : Fin d, (volume : Measure ℝ) (Ioc (m i : ℝ) ((m i : ℝ) + 1)) = 1 := fun i ↦ by
    rw [Real.volume_Ioc]
    norm_num
  simp [h1]

private lemma summable_prod_of_finite_fst {α β : Type*} [Finite α] {f : α × β → ℝ}
    (hf : ∀ a : α, Summable fun b : β ↦ f (a, b)) : Summable f := by
  classical
  have := Fintype.ofFinite α
  have hind : ∀ a : α, Summable (({p : α × β | p.1 = a}).indicator f) := fun a ↦ by
    let e : β ≃ ↥({p : α × β | p.1 = a}) :=
      { toFun := fun b ↦ ⟨(a, b), rfl⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨a', b'⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl) }
    have hcomp : Summable ((fun p : ↥({p : α × β | p.1 = a}) ↦ f p.1) ∘ e) := hf a
    exact (summable_subtype_iff_indicator).mp ((e.summable_iff).mp hcomp)
  refine (summable_sum (s := (Finset.univ : Finset α)) fun a _ ↦ hind a).congr fun p ↦ ?_
  rw [Finset.sum_eq_single p.1 (fun a _ ha ↦ Set.indicator_of_notMem (by simp [ha.symm]) _)
    (fun h ↦ False.elim (h (Finset.mem_univ _))), Set.indicator_of_mem (by simp)]

private lemma tsum_finset_sum_eq {ι α : Type*} (s : Finset ι) (F : ι → α → ℝ)
    (hF : ∀ i ∈ s, Summable (F i)) :
    (∑' a : α, ∑ i ∈ s, F i a) = ∑ i ∈ s, ∑' a : α, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hiF : Summable (F i) := hF i (Finset.mem_insert_self i s)
      have hsF : ∀ j ∈ s, Summable (F j) := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
      have hsSum : Summable fun a ↦ ∑ j ∈ s, F j a := summable_sum hsF
      simp_rw [Finset.sum_insert hi]
      rw [hiF.tsum_add hsSum, ih hsF]

private lemma tsum_iUnion_zero_coord_le {α : Type*} (n : ℕ) (z : α)
    {g : (Fin n → α) → ℝ} (hg0 : ∀ k, 0 ≤ g k) (hg_sum : Summable g) :
    (∑' k : ↥(⋃ i : Fin n, {k : Fin n → α | k i = z}), g k.1) ≤
      ∑ i : Fin n, ∑' k : ↥({k : Fin n → α | k i = z}), g k.1 := by
  classical
  let F : Fin n → (Fin n → α) → ℝ :=
    fun i k ↦ ({m : Fin n → α | m i = z}.indicator g) k
  have hind : ∀ k : Fin n → α,
      ((⋃ i : Fin n, {k : Fin n → α | k i = z}).indicator g) k ≤
        ∑ i : Fin n, F i k := fun k ↦ by
    by_cases hk : k ∈ ⋃ i : Fin n, {k : Fin n → α | k i = z}
    · rw [Set.indicator_of_mem hk]
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hk
      have hsingle : F i₀ k ≤ ∑ j : Fin n, F j k :=
        Finset.single_le_sum (f := fun j ↦ F j k)
          (fun j _ ↦ Set.indicator_nonneg (s := {m : Fin n → α | m j = z})
            (fun _ _ ↦ hg0 _) _)
          (Finset.mem_univ i₀)
      exact (Set.indicator_of_mem hi₀ g).symm.trans_le hsingle
    · rw [Set.indicator_of_notMem hk]
      exact Finset.sum_nonneg fun j _ ↦
        Set.indicator_nonneg (s := {m : Fin n → α | m j = z}) (fun _ _ ↦ hg0 _) _
  have hs_ind_r : ∀ i : Fin n, Summable (F i) := fun i ↦ hg_sum.indicator _
  have hts_eq : (∑' k : Fin n → α, ∑ i : Fin n, F i k) =
      ∑ i : Fin n, ∑' k : Fin n → α, F i k :=
    tsum_finset_sum_eq Finset.univ F (fun i _ ↦ hs_ind_r i)
  have hsum_ind :
      (∑ i : Fin n, ∑' k : ↥({k : Fin n → α | k i = z}), g k.1) =
        ∑ i : Fin n, ∑' k : Fin n → α, F i k :=
    Finset.sum_congr rfl fun i _ ↦ tsum_subtype {k : Fin n → α | k i = z} g
  rw [tsum_subtype (⋃ i : Fin n, {k : Fin n → α | k i = z}) g, hsum_ind, ← hts_eq]
  exact (hg_sum.indicator _).tsum_le_tsum hind (summable_sum fun i _ ↦ hs_ind_r i)

private lemma sum_nat_sub_pnat_le (d' : ℕ) {f : (Fin (d' + 1) → ℕ) → ℝ} (hf0 : ∀ m, 0 ≤ f m)
    (hs : Summable f) :
    (∑' m : Fin (d' + 1) → ℕ, f m) -
        (∑' k : Fin (d' + 1) → ℕ+, f (fun i ↦ k i)) ≤
      ∑ i : Fin (d' + 1), ∑' m : Fin d' → ℕ, f (Fin.insertNth i 0 m) := by
  let e : (Fin (d' + 1) → ℕ+) ↪ (Fin (d' + 1) → ℕ) :=
    ⟨fun k i ↦ k i, fun _ _ h ↦ funext fun i ↦ PNat.coe_injective (congrFun h i)⟩
  have he_range : Set.range e = {m : Fin (d' + 1) → ℕ | ∀ i : Fin (d' + 1), 0 < m i} := by
    ext m
    constructor
    · rintro ⟨k, rfl⟩ i; exact (k i).pos
    · intro hm; exact ⟨fun i ↦ ⟨m i, hm i⟩, rfl⟩
  have hsub_compl :
      (Set.range e)ᶜ ⊆ ⋃ i : Fin (d' + 1), {m : Fin (d' + 1) → ℕ | m i = 0} := by
    intro m hm
    rw [Set.mem_compl_iff, he_range, Set.mem_ofPred_eq, not_forall] at hm
    obtain ⟨i, hi⟩ := hm
    exact Set.mem_iUnion.mpr ⟨i, by simp only [Set.mem_ofPred_eq]; omega⟩
  have hts_diff :
      (∑' m : Fin (d' + 1) → ℕ, f m) - (∑' k : Fin (d' + 1) → ℕ+, f (fun i ↦ k i)) =
        ∑' m : ↥(Set.range e)ᶜ, f m.1 := by
    have hs1 : HasSum ((Set.range e).indicator f) (∑' m : ↥(Set.range e), f m.1) := by
      rw [tsum_subtype]; exact (hs.indicator _).hasSum
    have hs2 : HasSum ((Set.range e)ᶜ.indicator f) (∑' m : ↥(Set.range e)ᶜ, f m.1) := by
      rw [tsum_subtype]; exact (hs.indicator _).hasSum
    have hadd := hs1.add hs2
    have hind_sum : ∀ m, (Set.range e).indicator f m + (Set.range e)ᶜ.indicator f m = f m :=
      fun m ↦ congrFun (Set.indicator_self_add_compl (Set.range e) f) m
    have hsum_eq : ∑' m : Fin (d' + 1) → ℕ, f m =
        (∑' m : ↥(Set.range e), f m.1) + (∑' m : ↥(Set.range e)ᶜ, f m.1) :=
      (hadd.congr_fun fun m ↦ (hind_sum m).symm).tsum_eq
    have hrange_eq : (∑' m : ↥(Set.range e), f m.1) =
        ∑' k : Fin (d' + 1) → ℕ+, f (fun i ↦ k i) :=
      ((Equiv.ofInjective e e.injective).tsum_eq (fun m ↦ f m.1)).symm
    linarith
  rw [hts_diff]
  have hle_iUnion :
      (∑' m : ↥(Set.range e)ᶜ, f m.1) ≤
        ∑' m : ↥(⋃ i : Fin (d' + 1), {m : Fin (d' + 1) → ℕ | m i = 0}), f m.1 := by
    rw [tsum_subtype (Set.range e)ᶜ f,
      tsum_subtype (⋃ i : Fin (d' + 1), {m : Fin (d' + 1) → ℕ | m i = 0}) f]
    exact (hs.indicator _).tsum_le_tsum
      (fun m ↦ Set.indicator_le_indicator_of_subset hsub_compl hf0 m) (hs.indicator _)
  have hts_union :
      (∑' m : ↥(⋃ i : Fin (d' + 1), {m : Fin (d' + 1) → ℕ | m i = 0}), f m.1) ≤
        ∑ i : Fin (d' + 1), ∑' m : ↥({m : Fin (d' + 1) → ℕ | m i = 0}), f m.1 :=
    tsum_iUnion_zero_coord_le (d' + 1) (0 : ℕ) hf0 hs
  refine hle_iUnion.trans (hts_union.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  let eq_face : (Fin d' → ℕ) ≃ ↥({m : Fin (d' + 1) → ℕ | m i = 0}) :=
    { toFun := fun m ↦ ⟨Fin.insertNth i 0 m, by simp [Set.mem_ofPred_eq]⟩
      invFun := fun m ↦ Fin.removeNth i m.1
      left_inv := fun m ↦ by simp [Fin.removeNth_insertNth]
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by
        have h0 : m i = 0 := hm
        exact (Fin.insertNth_removeNth i (0 : ℕ) m).trans
          (Function.update_eq_self_iff.mpr h0.symm)) }
  exact (eq_face.tsum_eq (fun m ↦ f m.1)).symm

private lemma summable_planckDist_int (d : ℕ) {b q z : ℝ} (hb : 0 < b)
    (hz : IsAdmissibleActivity q 1 0 z) :
    Summable fun k : Fin d → ℤ ↦
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖) := by
  obtain ⟨C, _, hC⟩ := planckDist_le_exp_bound_zero zero_le_one hz
  refine Summable.of_nonneg_of_le (fun _ ↦ (planckDist_pos hz zero_le_one
    (mul_nonneg hb.le (norm_nonneg _))).le) (fun k ↦ ?_)
    ((summable_exp_neg_mul_norm_int d hb).mul_left C)
  exact (hC _ (mul_nonneg hb.le (norm_nonneg _))).trans_eq (by congr 2; ring)

private lemma box_sandwich_massless (d : ℕ) {b q z : ℝ} (hb : 0 < b)
    (hz : IsAdmissibleActivity q 1 0 z) :
    (∑' k : Fin d → ℕ+,
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ ((k i : ℕ) : ℝ))‖)) ≤
        ∫ x in Set.univ.pi (fun _ : Fin d ↦ Ioi (0 : ℝ)),
          planckDist q 1 z (b * ‖WithLp.toLp 2 x‖) ∧
      (∫ x in Set.univ.pi (fun _ : Fin d ↦ Ioi (0 : ℝ)),
          planckDist q 1 z (b * ‖WithLp.toLp 2 x‖)) ≤
        ∑' m : Fin d → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) := by
  let Q : (Fin d → ℕ) → Set (Fin d → ℝ) :=
    fun m ↦ Set.univ.pi fun i : Fin d ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1)
  let F : (Fin d → ℝ) → ℝ := fun x ↦ planckDist q 1 z (b * ‖WithLp.toLp 2 x‖)
  have hint_euc := integrable_planckDist_linear_radial (d := d) hb hz
  have hint_pi : Integrable F :=
    ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mpr hint_euc
  have hint_iUnion : IntegrableOn F (⋃ m : Fin d → ℕ, Q m) := by
    rw [unitBox_iUnion d]
    exact hint_pi.integrableOn
  have hiU := integral_iUnion (fun m ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
    (unitBox_disjoint d) hint_iUnion
  rw [unitBox_iUnion d] at hiU
  have hanti := antitoneOn_planckDist_radial (q := q) (z := z) hb.le hz
  have hQ_le : ∀ m : Fin d → ℕ,
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ ((m i + 1 : ℕ) : ℝ))‖) ≤
        ∫ x in Q m, F x := fun m ↦ by
    have hconst :
        ∫ _x in Q m, planckDist q 1 z
            (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ ((m i + 1 : ℕ) : ℝ))‖) =
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ ((m i + 1 : ℕ) : ℝ))‖) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, unitBox_volume_real d m, one_mul]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := (unitBox_volume_lt_top d m).ne))
      (hint_pi.integrableOn) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x hx ↦ ?_
    exact hanti (norm_nonneg _) (norm_nonneg _) (unitBox_norm_le m hx).2
  have hQ_ge : ∀ m : Fin d → ℕ,
      ∫ x in Q m, F x ≤
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) := fun m ↦ by
    have hconst :
        ∫ _x in Q m, planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) =
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, unitBox_volume_real d m, one_mul]
    rw [← hconst]
    refine setIntegral_mono_on (hint_pi.integrableOn)
      (integrableOn_const (hs := (unitBox_volume_lt_top d m).ne))
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x hx ↦ ?_
    exact hanti (norm_nonneg _) (norm_nonneg _) (unitBox_norm_le m hx).1
  have hs_nat : Summable fun m : Fin d → ℕ ↦
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) := by
    have hZ := summable_planckDist_int d hb hz
    let coeN : (Fin d → ℕ) → (Fin d → ℤ) := fun m i ↦ (m i : ℤ)
    refine (hZ.comp_injective fun m₁ m₂ hm ↦ funext fun i ↦
      Int.ofNat.inj (congrFun hm i)).congr fun m ↦ rfl
  have hs_intQ : Summable fun m : Fin d → ℕ ↦ ∫ x in Q m, F x := by
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) hQ_ge hs_nat
    exact setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦
      (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le
  let shift : (Fin d → ℕ) ≃ (Fin d → ℕ+) :=
    { toFun := fun m i ↦ ⟨m i + 1, Nat.succ_pos _⟩
      invFun := fun k i ↦ (k i : ℕ) - 1
      left_inv := fun m ↦ by ext i; simp
      right_inv := fun k ↦ funext fun i ↦ Subtype.ext (Nat.sub_add_cancel (k i).pos) }
  have hs_pnat : Summable fun k : Fin d → ℕ+ ↦
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ ((k i : ℕ) : ℝ))‖) :=
    shift.summable_iff.mp (Summable.of_nonneg_of_le
      (fun _ ↦ (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le)
      hQ_le hs_intQ)
  constructor
  · rw [hiU, ← shift.tsum_eq]
    exact (shift.summable_iff.mpr hs_pnat).tsum_le_tsum hQ_le hs_intQ
  · rw [hiU]
    exact hs_intQ.tsum_le_tsum hQ_ge hs_nat

private lemma tsum_int_le_two_pow_mul_nat (d : ℕ) {b q z : ℝ} (hb : 0 < b)
    (hz : IsAdmissibleActivity q 1 0 z) :
    (∑' k : Fin d → ℤ, planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖)) ≤
      (2 : ℝ) ^ d *
        ∑' m : Fin d → ℕ, planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) := by
  have hZ := summable_planckDist_int d hb hz
  have hN : Summable fun m : Fin d → ℕ ↦
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) :=
    hZ.comp_injective fun m₁ m₂ hm ↦ funext fun i ↦ Int.ofNat.inj (congrFun hm i)
  let Φ : (Fin d → Bool) × (Fin d → ℕ) → (Fin d → ℤ) :=
    fun ⟨s, m⟩ i ↦ if s i then (m i : ℤ) else -(m i : ℤ)
  let g : (Fin d → ℤ) → (Fin d → Bool) × (Fin d → ℕ) :=
    fun k ↦ (fun i ↦ decide (0 ≤ k i), fun i ↦ (k i).natAbs)
  have hΦ_g : ∀ k : Fin d → ℤ, Φ (g k) = k := fun k ↦ funext fun i ↦ by
    rcases le_or_gt 0 (k i) with hk | hk
    · simp [Φ, g, hk, Int.natAbs_of_nonneg hk]
    · simp [Φ, g, not_le.mpr hk, Int.ofNat_natAbs_of_nonpos hk.le]
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have := congrArg Φ h
    simpa [hΦ_g] using this
  have hnorm_Φ : ∀ s : Fin d → Bool, ∀ m : Fin d → ℕ,
      ‖WithLp.toLp 2 (fun i : Fin d ↦ (Φ (s, m) i : ℝ))‖ =
        ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ := fun s m ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases s i <;> simp [Φ]
  have hs_pair : Summable fun p : (Fin d → Bool) × (Fin d → ℕ) ↦
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (Φ p i : ℝ))‖) :=
    summable_prod_of_finite_fst fun s ↦ hN.congr fun m ↦ by rw [hnorm_Φ s m]
  have hsplit : (∑' p : (Fin d → Bool) × (Fin d → ℕ),
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (Φ p i : ℝ))‖)) =
      (2 : ℝ) ^ d *
        ∑' m : Fin d → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) := by
    rw [hs_pair.tsum_prod' (fun s ↦ hN.congr fun m ↦ by rw [hnorm_Φ s m])]
    have hconst : ∀ s : Fin d → Bool,
        (∑' m : Fin d → ℕ,
            planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (Φ (s, m) i : ℝ))‖)) =
          ∑' m : Fin d → ℕ,
            planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) :=
      fun s ↦ tsum_congr fun m ↦ by rw [hnorm_Φ]
    simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [← hsplit]
  exact hZ.tsum_le_tsum_of_inj g hg_inj
    (fun _ _ ↦ (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le)
    (fun k ↦ by rw [hΦ_g k]) hs_pair

private lemma tsum_nat_massless_isBigO (q z : ℝ) (hz : IsAdmissibleActivity q 1 0 z) :
    ∀ d : ℕ,
      (fun b : ℝ ↦
          ∑' m : Fin d → ℕ, planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖))
        =O[𝓝[>] 0] fun b : ℝ ↦ b ^ (-(d : ℤ)) := by
  intro d
  induction d with
  | zero =>
    refine IsBigO.of_bound (planckDist q 1 z 0) ?_
    filter_upwards [eventually_mem_nhdsWithin] with b _
    have huniq : (∑' m : Fin 0 → ℕ,
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin 0 ↦ (m i : ℝ))‖)) =
        planckDist q 1 z 0 := by
      rw [tsum_fintype, Fintype.sum_unique]
      simp [EuclideanSpace.norm_eq]
    rw [huniq, Real.norm_of_nonneg (planckDist_pos hz zero_le_one le_rfl).le, Nat.cast_zero,
      neg_zero, zpow_zero, norm_one, mul_one]
  | succ d ih =>
    have hradial_bd :
        (fun b : ℝ ↦ ∫ x in Set.univ.pi (fun _ : Fin (d + 1) ↦ Ioi (0 : ℝ)),
            planckDist q 1 z (b * ‖WithLp.toLp 2 x‖))
          =O[𝓝[>] 0] fun b : ℝ ↦ b ^ (-((d + 1 : ℕ) : ℤ)) := by
      set I₀ : ℝ := ∫ y in Ioi (0 : ℝ), y ^ d / (z⁻¹ * Real.exp y - q)
      set C₀ : ℝ := solidAngle (d + 1) / (2 : ℝ) ^ (d + 1) * I₀
      refine IsBigO.of_bound |C₀| ?_
      filter_upwards [eventually_mem_nhdsWithin] with b (hb : 0 < b)
      have hint := integrable_planckDist_linear_radial (d := d + 1) hb hz
      have hposO := integral_posOrthant_eq (d := d + 1)
        (g := fun r : ℝ ↦ planckDist q 1 z (b * r)) hint
      have hrad := integral_radial_solidAngle (d := d + 1) (Nat.succ_pos d)
        (g := fun r : ℝ ↦ planckDist q 1 z (b * r)) hint
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun y : ℝ ↦ y ^ d / (z⁻¹ * Real.exp y - q)) 0 hb
      simp only [mul_zero, smul_eq_mul] at hsub
      have hcongr : (∫ r in Ioi (0 : ℝ), r ^ d * planckDist q 1 z (b * r)) =
          b ^ (-((d + 1 : ℕ) : ℤ)) * I₀ := by
        have h1 : (∫ r in Ioi (0 : ℝ), r ^ d * planckDist q 1 z (b * r)) =
            b ^ (-(d : ℤ)) * ∫ r in Ioi (0 : ℝ), (b * r) ^ d / (z⁻¹ * Real.exp (b * r) - q) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          rw [planckDist_def, one_mul, mul_pow, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
          field_simp [hb.ne']
        rw [h1, hsub, ← mul_assoc]
        congr 1
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv_rev, mul_comm b, ← pow_succ]
      have hid : ∫ x in Set.univ.pi (fun _ : Fin (d + 1) ↦ Ioi (0 : ℝ)),
          planckDist q 1 z (b * ‖WithLp.toLp 2 x‖) =
          C₀ * b ^ (-((d + 1 : ℕ) : ℤ)) := by
        have h1 : (2 : ℝ) ^ (d + 1) * ∫ x in Set.univ.pi (fun _ : Fin (d + 1) ↦ Ioi (0 : ℝ)),
            planckDist q 1 z (b * ‖WithLp.toLp 2 x‖) =
            solidAngle (d + 1) * (b ^ (-((d + 1 : ℕ) : ℤ)) * I₀) := by
          rw [hposO, hrad, Nat.add_sub_cancel, hcongr]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
        calc
          ∫ x in Set.univ.pi (fun _ : Fin (d + 1) ↦ Ioi (0 : ℝ)),
              planckDist q 1 z (b * ‖WithLp.toLp 2 x‖)
              = (solidAngle (d + 1) * (b ^ (-((d + 1 : ℕ) : ℤ)) * I₀)) /
                  (2 : ℝ) ^ (d + 1) := (eq_div_iff h2p.ne').mpr (by linarith)
          _ = C₀ * b ^ (-((d + 1 : ℕ) : ℤ)) := by simp only [C₀]; ring
      rw [hid, norm_mul, Real.norm_eq_abs]
    have hface_bd :
        (fun b : ℝ ↦
            ((d + 1 : ℕ) : ℝ) * ∑' m : Fin d → ℕ,
              planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖))
          =O[𝓝[>] 0] fun b : ℝ ↦ b ^ (-((d + 1 : ℕ) : ℤ)) := by
      have hpow_O : (fun b : ℝ ↦ b ^ (-(d : ℤ))) =O[𝓝[>] 0]
          fun b : ℝ ↦ b ^ (-((d + 1 : ℕ) : ℤ)) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with b hb
        rw [one_mul, Real.norm_of_nonneg (zpow_nonneg hb.1.le _),
          Real.norm_of_nonneg (zpow_nonneg hb.1.le _), zpow_neg, zpow_neg, zpow_natCast,
          zpow_natCast]
        exact inv_anti₀ (pow_pos hb.1 _) (pow_le_pow_of_le_one hb.1.le hb.2.le (Nat.le_succ d))
      exact (ih.const_mul_left _).trans hpow_O
    obtain ⟨C₁, hC₁⟩ := hradial_bd.bound
    obtain ⟨C₂, hC₂⟩ := hface_bd.bound
    refine IsBigO.of_bound (max C₁ 0 + max C₂ 0) ?_
    filter_upwards [hC₁, hC₂, eventually_mem_nhdsWithin] with b hb₁ hb₂ (hb : 0 < b)
    have hbox := box_sandwich_massless (d + 1) hb hz
    have hZ : Summable fun m : Fin (d + 1) → ℕ ↦
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d + 1) ↦ (m i : ℝ))‖) := by
      obtain ⟨C, _, hC⟩ := planckDist_le_exp_bound_zero zero_le_one hz
      have hZ_int := (summable_exp_neg_mul_norm_int (d + 1) hb).mul_left C
      let coeN : (Fin (d + 1) → ℕ) → (Fin (d + 1) → ℤ) := fun m i ↦ (m i : ℤ)
      refine Summable.of_nonneg_of_le (fun _ ↦ (planckDist_pos hz zero_le_one
        (mul_nonneg hb.le (norm_nonneg _))).le) (fun m ↦ ?_)
        (hZ_int.comp_injective fun m₁ m₂ hm ↦ funext fun i ↦ Int.ofNat.inj (congrFun hm i))
      exact (hC _ (mul_nonneg hb.le (norm_nonneg _))).trans_eq (by
        congr 1; simp [neg_mul])
    have hsub := sum_nat_sub_pnat_le d (fun _ ↦
      (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le) hZ
    have hface_eq : ∀ i : Fin (d + 1),
        (∑' m : Fin d → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun j : Fin (d + 1) ↦
            ((Fin.insertNth (α := fun _ ↦ ℕ) i 0 m j : ℕ) : ℝ))‖)) =
          ∑' m : Fin d → ℕ, planckDist q 1 z (b * ‖WithLp.toLp 2 (fun j : Fin d ↦ (m j : ℝ))‖) :=
      fun i ↦ tsum_congr fun m ↦ by
        congr 2
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        change (∑ j : Fin (d + 1), ((Fin.insertNth (α := fun _ ↦ ℕ) i 0 m j : ℕ) : ℝ) ^ 2) =
          ∑ j : Fin d, (m j : ℝ) ^ 2
        rw [Fin.sum_univ_succAbove _ i]
        simp
    simp_rw [hface_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
    have hsum_nonneg : 0 ≤ ∑' m : Fin (d + 1) → ℕ,
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d + 1) ↦ (m i : ℝ))‖) :=
      tsum_nonneg fun _ ↦ (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le
    have hint_nonneg : 0 ≤ ∫ x in Set.univ.pi (fun _ : Fin (d + 1) ↦ Ioi (0 : ℝ)),
        planckDist q 1 z (b * ‖WithLp.toLp 2 x‖) :=
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun _ _ ↦
        (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le
    have hf2_nonneg : 0 ≤ ((d + 1 : ℕ) : ℝ) * ∑' m : Fin d → ℕ,
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) := by
      refine mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦
        (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le)
    rw [Real.norm_of_nonneg hsum_nonneg]
    rw [Real.norm_of_nonneg hint_nonneg, Real.norm_of_nonneg (zpow_nonneg hb.le _)] at hb₁
    rw [Real.norm_of_nonneg hf2_nonneg, Real.norm_of_nonneg (zpow_nonneg hb.le _)] at hb₂
    have hbound1 : (∑' m : Fin (d + 1) → ℕ,
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d + 1) ↦ (m i : ℝ))‖)) ≤
        (∫ x in Set.univ.pi (fun _ : Fin (d + 1) ↦ Ioi (0 : ℝ)),
          planckDist q 1 z (b * ‖WithLp.toLp 2 x‖)) +
        ((d + 1 : ℕ) : ℝ) * ∑' m : Fin d → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) := by
      linarith [hbox.1, hsub]
    calc
      ∑' m : Fin (d + 1) → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d + 1) ↦ (m i : ℝ))‖)
          ≤ max C₁ 0 * ‖b ^ (-((d + 1 : ℕ) : ℤ))‖ +
              max C₂ 0 * ‖b ^ (-((d + 1 : ℕ) : ℤ))‖ := by
            have h1 : ∫ x in Set.univ.pi (fun _ : Fin (d + 1) ↦ Ioi (0 : ℝ)),
                planckDist q 1 z (b * ‖WithLp.toLp 2 x‖) ≤
                max C₁ 0 * ‖b ^ (-((d + 1 : ℕ) : ℤ))‖ := by
              refine hb₁.trans ?_
              rw [Real.norm_of_nonneg (zpow_nonneg hb.le _)]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hb.le _)
            have h2 : ((d + 1 : ℕ) : ℝ) * ∑' m : Fin d → ℕ,
                planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖) ≤
                max C₂ 0 * ‖b ^ (-((d + 1 : ℕ) : ℤ))‖ := by
              refine hb₂.trans ?_
              rw [Real.norm_of_nonneg (zpow_nonneg hb.le _)]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hb.le _)
            linarith
      _ = (max C₁ 0 + max C₂ 0) * ‖b ^ (-((d + 1 : ℕ) : ℤ))‖ := by ring


private lemma massless_int_pnat_bounds (d' : ℕ) {b q z : ℝ} (hb : 0 < b)
    (hz : IsAdmissibleActivity q 1 0 z) :
    0 ≤ (∑' k : Fin (d' + 1) → ℤ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (k i : ℝ))‖)) -
        (2 : ℝ) ^ (d' + 1) * ∑' m : Fin (d' + 1) → ℕ+,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ ((m i : ℕ) : ℝ))‖) ∧
      (∑' k : Fin (d' + 1) → ℤ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (k i : ℝ))‖)) -
        (2 : ℝ) ^ (d' + 1) * ∑' m : Fin (d' + 1) → ℕ+,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ ((m i : ℕ) : ℝ))‖) ≤
        (2 : ℝ) ^ (d' + 1) * ((d' + 1 : ℕ) : ℝ) * ∑' m : Fin d' → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d' ↦ (m i : ℝ))‖) := by
  have hZ := summable_planckDist_int (d' + 1) hb hz
  let Φ : (Fin (d' + 1) → Bool) × (Fin (d' + 1) → ℕ+) → (Fin (d' + 1) → ℤ) :=
    fun p i ↦ if p.1 i then ((p.2 i : ℕ) : ℤ) else -((p.2 i : ℕ) : ℤ)
  have hΦ_inj : Function.Injective Φ := by
    intro p₁ p₂ heq
    have hcoord : ∀ i : Fin (d' + 1), p₁.1 i = p₂.1 i ∧ p₁.2 i = p₂.2 i := fun i ↦ by
      have hi := congrFun heq i
      cases hs1 : p₁.1 i <;> cases hs2 : p₂.1 i <;>
        simp only [Φ, hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hi
      · exact ⟨rfl, PNat.coe_injective (Int.ofNat.inj (neg_inj.mp hi))⟩
      · have hk1 : -((p₁.2 i : ℕ) : ℤ) < 0 :=
          neg_lt_zero.mpr (Int.natCast_pos.mpr (p₁.2 i).pos)
        have hk2 : (0 : ℤ) < ((p₂.2 i : ℕ) : ℤ) := Int.natCast_pos.mpr (p₂.2 i).pos
        omega
      · have hk1 : (0 : ℤ) < ((p₁.2 i : ℕ) : ℤ) := Int.natCast_pos.mpr (p₁.2 i).pos
        have hk2 : -((p₂.2 i : ℕ) : ℤ) < 0 :=
          neg_lt_zero.mpr (Int.natCast_pos.mpr (p₂.2 i).pos)
        omega
      · exact ⟨rfl, PNat.coe_injective (Int.ofNat.inj hi)⟩
    exact Prod.ext (funext fun i ↦ (hcoord i).1) (funext fun i ↦ (hcoord i).2)
  have hΦ_range : Set.range Φ = {k : Fin (d' + 1) → ℤ | ∀ i : Fin (d' + 1), k i ≠ 0} := by
    ext k
    constructor
    · rintro ⟨⟨s, m⟩, rfl⟩ i
      cases hs : s i
      · simp only [Φ, hs, Bool.false_eq_true, ↓reduceIte, neg_ne_zero]
        exact_mod_cast (m i).ne_zero
      · simp only [Φ, hs, ↓reduceIte]
        exact_mod_cast (m i).ne_zero
    · intro hk
      refine ⟨(fun i ↦ decide (0 < k i), fun i ↦ ⟨(k i).natAbs, Int.natAbs_pos.mpr (hk i)⟩),
        funext fun i ↦ ?_⟩
      rcases lt_or_gt_of_ne (hk i) with hlt | hgt
      · simp [Φ, not_lt.mpr hlt.le, Int.ofNat_natAbs_of_nonpos hlt.le]
      · simp [Φ, hgt, Int.natAbs_of_nonneg hgt.le]
  have hnorm_Φ : ∀ s : Fin (d' + 1) → Bool, ∀ m : Fin (d' + 1) → ℕ+,
      ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (Φ (s, m) i : ℝ))‖ =
        ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ ((m i : ℕ) : ℝ))‖ := fun s m ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases s i <;> simp [Φ]
  let e_pos : (Fin (d' + 1) → ℕ+) → (Fin (d' + 1) → ℤ) := fun m ↦ Φ (fun _ ↦ true, m)
  have he_inj : Function.Injective e_pos := fun m₁ m₂ hm ↦ by
    have hm' : Φ (fun _ ↦ true, m₁) = Φ (fun _ ↦ true, m₂) := hm
    exact congrArg Prod.snd (@hΦ_inj (fun _ ↦ true, m₁) (fun _ ↦ true, m₂) hm')
  have hs_pnat : Summable fun m : Fin (d' + 1) → ℕ+ ↦
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ ((m i : ℕ) : ℝ))‖) :=
    (hZ.comp_injective he_inj).congr fun m ↦ by
      dsimp only [Function.comp_def, e_pos]; rw [hnorm_Φ]
  have hs_prod : Summable fun p : (Fin (d' + 1) → Bool) × (Fin (d' + 1) → ℕ+) ↦
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (Φ p i : ℝ))‖) :=
    summable_prod_of_finite_fst fun s ↦ hs_pnat.congr fun m ↦ by rw [hnorm_Φ s m]
  let g : (Fin (d' + 1) → ℤ) → ℝ :=
    fun k ↦ planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (k i : ℝ))‖)
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦
    (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le
  have hstrict_eq : (∑' k : ↥(Set.range Φ), g k.1) =
      (2 : ℝ) ^ (d' + 1) * ∑' m : Fin (d' + 1) → ℕ+,
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ ((m i : ℕ) : ℝ))‖) := by
    rw [← (Equiv.ofInjective Φ hΦ_inj).tsum_eq]
    simp_rw [Equiv.ofInjective_apply]
    change (∑' p : (Fin (d' + 1) → Bool) × (Fin (d' + 1) → ℕ+),
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (Φ p i : ℝ))‖)) = _
    rw [hs_prod.tsum_prod' (fun s ↦ hs_pnat.congr fun m ↦ by rw [hnorm_Φ s m])]
    have hconst : ∀ s : Fin (d' + 1) → Bool,
        (∑' m : Fin (d' + 1) → ℕ+,
            planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (Φ (s, m) i : ℝ))‖)) =
          ∑' m : Fin (d' + 1) → ℕ+,
            planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ ((m i : ℕ) : ℝ))‖) :=
      fun s ↦ tsum_congr fun m ↦ by rw [hnorm_Φ]
    simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  constructor
  · rw [← hstrict_eq, tsum_subtype (Set.range Φ) g]
    exact sub_nonneg.mpr ((hZ.indicator _).tsum_le_tsum
      (Set.indicator_le' (fun _ _ ↦ le_rfl) fun k _ ↦ hg_nn k) hZ)
  · rw [← hstrict_eq]
    have hdiff_compl : (∑' k, g k) - (∑' k : ↥(Set.range Φ), g k.1) =
        ∑' k : ↥(Set.range Φ)ᶜ, g k.1 := by
      have hs1 : HasSum ((Set.range Φ).indicator g) (∑' k : ↥(Set.range Φ), g k.1) := by
        rw [tsum_subtype]; exact (hZ.indicator _).hasSum
      have hs2 : HasSum ((Set.range Φ)ᶜ.indicator g) (∑' k : ↥(Set.range Φ)ᶜ, g k.1) := by
        rw [tsum_subtype]; exact (hZ.indicator _).hasSum
      have hsum_eq : (∑' k, g k) =
          (∑' k : ↥(Set.range Φ), g k.1) + (∑' k : ↥(Set.range Φ)ᶜ, g k.1) :=
        ((hs1.add hs2).congr_fun fun k ↦
          (congrFun (Set.indicator_self_add_compl (Set.range Φ) g) k).symm).tsum_eq
      linarith
    rw [hdiff_compl]
    have hsub_c : (Set.range Φ)ᶜ ⊆ ⋃ i : Fin (d' + 1), {k : Fin (d' + 1) → ℤ | k i = 0} := by
      intro k hk
      rw [Set.mem_compl_iff, hΦ_range, Set.mem_ofPred_eq, not_forall] at hk
      obtain ⟨i, hi⟩ := hk
      exact Set.mem_iUnion.mpr ⟨i, not_ne_iff.mp hi⟩
    have hle1 : (∑' k : ↥(Set.range Φ)ᶜ, g k.1) ≤
        ∑' k : ↥(⋃ i : Fin (d' + 1), {k : Fin (d' + 1) → ℤ | k i = 0}), g k.1 := by
      rw [tsum_subtype (Set.range Φ)ᶜ g,
        tsum_subtype (⋃ i : Fin (d' + 1), {k : Fin (d' + 1) → ℤ | k i = 0}) g]
      exact (hZ.indicator _).tsum_le_tsum
        (fun k ↦ Set.indicator_le_indicator_of_subset hsub_c hg_nn k) (hZ.indicator _)
    have hle2 : (∑' k : ↥(⋃ i : Fin (d' + 1), {k : Fin (d' + 1) → ℤ | k i = 0}), g k.1) ≤
        ∑ i : Fin (d' + 1), ∑' k : ↥({k : Fin (d' + 1) → ℤ | k i = 0}), g k.1 :=
      tsum_iUnion_zero_coord_le (d' + 1) (0 : ℤ) hg_nn hZ
    have hface_int : ∀ i : Fin (d' + 1),
        (∑' k : ↥({k : Fin (d' + 1) → ℤ | k i = 0}), g k.1) ≤
          (2 : ℝ) ^ d' * ∑' m : Fin d' → ℕ,
            planckDist q 1 z (b * ‖WithLp.toLp 2 (fun j : Fin d' ↦ (m j : ℝ))‖) := fun i ↦ by
      let eq_face : (Fin d' → ℤ) ≃ ↥({k : Fin (d' + 1) → ℤ | k i = 0}) :=
        { toFun := fun k ↦ ⟨Fin.insertNth i 0 k, by simp [Set.mem_ofPred_eq]⟩
          invFun := fun k ↦ Fin.removeNth i k.1
          left_inv := fun k ↦ by simp [Fin.removeNth_insertNth]
          right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (by
            have h0 : k i = 0 := hk
            exact (Fin.insertNth_removeNth i (0 : ℤ) k).trans
              (Function.update_eq_self_iff.mpr h0.symm)) }
      rw [← eq_face.tsum_eq]
      have hcongr_norm : ∀ k : Fin d' → ℤ,
          ‖WithLp.toLp 2 (fun j : Fin (d' + 1) ↦ ((eq_face k).1 j : ℝ))‖ =
            ‖WithLp.toLp 2 (fun j : Fin d' ↦ (k j : ℝ))‖ := fun k ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        change (∑ j : Fin (d' + 1),
            ((Fin.insertNth (α := fun _ ↦ ℤ) i 0 k j : ℤ) : ℝ) ^ 2) =
          ∑ j : Fin d', (k j : ℝ) ^ 2
        rw [Fin.sum_univ_succAbove _ i]
        simp
      have hsum_congr : (∑' k : Fin d' → ℤ, g (eq_face k).1) =
          ∑' k : Fin d' → ℤ,
            planckDist q 1 z (b * ‖WithLp.toLp 2 (fun j : Fin d' ↦ (k j : ℝ))‖) :=
        tsum_congr fun k ↦ by dsimp only [g]; rw [hcongr_norm k]
      rw [hsum_congr]
      exact tsum_int_le_two_pow_mul_nat d' hb hz
    let S_bd : ℝ := ∑' m : Fin d' → ℕ,
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun j : Fin d' ↦ (m j : ℝ))‖)
    have hS_nn : 0 ≤ S_bd := tsum_nonneg fun _ ↦
      (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le
    have h2 : (2 : ℝ) ^ d' ≤ (2 : ℝ) ^ (d' + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ d')
    refine hle1.trans (hle2.trans ((Finset.sum_le_sum fun i _ ↦ hface_int i).trans ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      ((d' + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d' * S_bd)
          = (2 : ℝ) ^ d' * (((d' + 1 : ℕ) : ℝ) * S_bd) := by ring
      _ ≤ (2 : ℝ) ^ (d' + 1) * (((d' + 1 : ℕ) : ℝ) * S_bd) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg _) hS_nn)
      _ = (2 : ℝ) ^ (d' + 1) * ((d' + 1 : ℕ) : ℝ) * S_bd := by ring

private lemma massless_int_sub_orthant_le (d' : ℕ) {b q z : ℝ} (hb : 0 < b)
    (hz : IsAdmissibleActivity q 1 0 z) :
    |(∑' k : Fin (d' + 1) → ℤ,
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (k i : ℝ))‖)) -
      (2 : ℝ) ^ (d' + 1) * ∫ x in Set.univ.pi (fun _ : Fin (d' + 1) ↦ Ioi (0 : ℝ)),
        planckDist q 1 z (b * ‖WithLp.toLp 2 x‖)| ≤
      (2 : ℝ) ^ (d' + 1 + 1) * ((d' + 1 : ℕ) : ℝ) *
        ∑' m : Fin d' → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d' ↦ (m i : ℝ))‖) := by
  have hZ := summable_planckDist_int (d' + 1) hb hz
  have ⟨hZ_diff_nonneg, hZ_diff_le⟩ := massless_int_pnat_bounds d' hb hz
  have hbox := box_sandwich_massless (d' + 1) hb hz
  have hN : Summable fun m : Fin (d' + 1) → ℕ ↦
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (m i : ℝ))‖) :=
    hZ.comp_injective fun m₁ m₂ hm ↦ funext fun i ↦ Int.ofNat.inj (congrFun hm i)
  have hsub := sum_nat_sub_pnat_le d' (fun _ ↦
    (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le) hN
  have hface_eq : ∀ i : Fin (d' + 1),
      (∑' m : Fin d' → ℕ,
        planckDist q 1 z (b * ‖WithLp.toLp 2 (fun j : Fin (d' + 1) ↦
          ((Fin.insertNth (α := fun _ ↦ ℕ) i 0 m j : ℕ) : ℝ))‖)) =
        ∑' m : Fin d' → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun j : Fin d' ↦ (m j : ℝ))‖) := fun i ↦ by
    refine tsum_congr fun m ↦ ?_
    congr 2
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    change (∑ j : Fin (d' + 1),
        ((Fin.insertNth (α := fun _ ↦ ℕ) i 0 m j : ℕ) : ℝ) ^ 2) =
      ∑ j : Fin d', (m j : ℝ) ^ 2
    rw [Fin.sum_univ_succAbove _ i]
    simp
  simp_rw [hface_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
  have hint_diff_nonneg :
      0 ≤ (2 : ℝ) ^ (d' + 1) * (∫ x in Set.univ.pi (fun _ : Fin (d' + 1) ↦ Ioi (0 : ℝ)),
            planckDist q 1 z (b * ‖WithLp.toLp 2 x‖)) -
          (2 : ℝ) ^ (d' + 1) * ∑' m : Fin (d' + 1) → ℕ+,
            planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ ((m i : ℕ) : ℝ))‖) := by
    have := mul_le_mul_of_nonneg_left hbox.1 (by positivity : 0 ≤ (2 : ℝ) ^ (d' + 1))
    linarith
  have hint_diff_le :
      (2 : ℝ) ^ (d' + 1) * (∫ x in Set.univ.pi (fun _ : Fin (d' + 1) ↦ Ioi (0 : ℝ)),
            planckDist q 1 z (b * ‖WithLp.toLp 2 x‖)) -
          (2 : ℝ) ^ (d' + 1) * ∑' m : Fin (d' + 1) → ℕ+,
            planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ ((m i : ℕ) : ℝ))‖) ≤
        (2 : ℝ) ^ (d' + 1) * ((d' + 1 : ℕ) : ℝ) * ∑' m : Fin d' → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d' ↦ (m i : ℝ))‖) := by
    have hmul := mul_le_mul_of_nonneg_left hbox.2 (by positivity : 0 ≤ (2 : ℝ) ^ (d' + 1))
    have hmul2 := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (2 : ℝ) ^ (d' + 1))
    rw [mul_sub, ← mul_assoc] at hmul2
    linarith
  have hsplit_abs :
      |(∑' k : Fin (d' + 1) → ℤ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (k i : ℝ))‖)) -
        (2 : ℝ) ^ (d' + 1) * ∫ x in Set.univ.pi (fun _ : Fin (d' + 1) ↦ Ioi (0 : ℝ)),
          planckDist q 1 z (b * ‖WithLp.toLp 2 x‖)| ≤
        (2 : ℝ) ^ (d' + 1) * ((d' + 1 : ℕ) : ℝ) * ∑' m : Fin d' → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d' ↦ (m i : ℝ))‖) := by
    rw [abs_le]
    constructor <;> linarith
  have h2 : (2 : ℝ) ^ (d' + 1) ≤ (2 : ℝ) ^ (d' + 1 + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hnn : 0 ≤ ∑' m : Fin d' → ℕ,
      planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d' ↦ (m i : ℝ))‖) :=
    tsum_nonneg fun _ ↦ (planckDist_pos hz zero_le_one (mul_nonneg hb.le (norm_nonneg _))).le
  calc
    |(∑' k : Fin (d' + 1) → ℤ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin (d' + 1) ↦ (k i : ℝ))‖)) -
        (2 : ℝ) ^ (d' + 1) * ∫ x in Set.univ.pi (fun _ : Fin (d' + 1) ↦ Ioi (0 : ℝ)),
          planckDist q 1 z (b * ‖WithLp.toLp 2 x‖)|
        ≤ (2 : ℝ) ^ (d' + 1) * ((d' + 1 : ℕ) : ℝ) * ∑' m : Fin d' → ℕ,
            planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d' ↦ (m i : ℝ))‖) := hsplit_abs
    _ ≤ (2 : ℝ) ^ (d' + 1 + 1) * ((d' + 1 : ℕ) : ℝ) * ∑' m : Fin d' → ℕ,
          planckDist q 1 z (b * ‖WithLp.toLp 2 (fun i : Fin d' ↦ (m i : ℝ))‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)) hnn

/-- Sharp $O(\beta^{-(d-1)})$ remainder estimate for Proposition `\ref{lere}` (massless torus). -/
theorem torusMasslessNumber_isBigO_error {d : ℕ} (hd : 1 ≤ d) {h c L q z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L)
    (_hq0 : -1 ≤ q) (_hq1 : q ≤ 1) (hz : IsAdmissibleActivity q 1 0 z) :
    (fun β : ℝ ↦
      torusMasslessNumber d h c L q β z -
        (L ^ d * solidAngle d / (c ^ d * h ^ (d - 1)) *
          ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp y - q)) / β ^ d) =O[𝓝[>] 0]
      fun β : ℝ ↦ β ^ (-((d : ℤ) - 1)) := by
  set a : ℝ := c * h / L
  have ha : 0 < a := by positivity
  have hO_nat := tsum_nat_massless_isBigO q z hz (d - 1)
  have hO_scale : (fun β : ℝ ↦
      ∑' m : Fin (d - 1) → ℕ,
        planckDist q 1 z ((a * β) * ‖WithLp.toLp 2 (fun i : Fin (d - 1) ↦ (m i : ℝ))‖))
      =O[𝓝[>] 0] fun β : ℝ ↦ β ^ (-((d : ℤ) - 1)) := by
    have hmul_tend : Tendsto (fun β : ℝ ↦ a * β) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun β : ℝ ↦ a * β)
        (Tendsto.mono_left (by simpa using (continuous_const_mul a).tendsto 0) nhdsWithin_le_nhds)
        (by filter_upwards [eventually_mem_nhdsWithin] with β hβ; exact mul_pos ha hβ)
    have hcomp := hO_nat.comp_tendsto hmul_tend
    refine hcomp.trans ?_
    refine IsBigO.of_bound (a ^ (-((d - 1 : ℕ) : ℤ))) ?_
    filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
    have hexp : (-((d - 1 : ℕ) : ℤ)) = -((d : ℤ) - 1) := by omega
    dsimp only [Function.comp_def]
    rw [hexp, mul_zpow, Real.norm_of_nonneg (mul_nonneg (zpow_nonneg ha.le _)
      (zpow_nonneg hβ.le _)), Real.norm_of_nonneg (zpow_nonneg hβ.le _)]
  obtain ⟨C₀, hC₀⟩ := hO_scale.bound
  have hdiff_bd : ∀ β ∈ Ioi (0 : ℝ),
      |(∑' k : Fin d → ℤ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖)) -
        (2 : ℝ) ^ d * ∫ x in Set.univ.pi (fun _ : Fin d ↦ Ioi (0 : ℝ)),
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 x‖)| ≤
      (2 : ℝ) ^ (d + 1) * (d : ℝ) *
        ∑' m : Fin (d - 1) → ℕ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin (d - 1) ↦ (m i : ℝ))‖) := by
    intro β (hβ : 0 < β)
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact massless_int_sub_orthant_le d' (mul_pos ha hβ) hz
  refine IsBigO.of_bound (h * ((2 : ℝ) ^ (d + 1) * (d : ℝ) * max C₀ 0)) ?_
  filter_upwards [hC₀, eventually_mem_nhdsWithin] with β hC₀_bd (hβ : 0 < β)
  have hint := integrable_planckDist_linear_radial (d := d) (mul_pos ha hβ) hz
  have hposO := integral_posOrthant_eq (d := d)
    (g := fun r : ℝ ↦ planckDist q 1 z ((a * β) * r)) hint
  have hrad := integral_radial_solidAngle hd (g := fun r : ℝ ↦ planckDist q 1 z ((a * β) * r)) hint
  have hchange :
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * planckDist q 1 z ((a * β) * r)) =
        (a * β) ^ (-(d : ℤ)) * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp y - q) := by
    have h1 : (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * planckDist q 1 z ((a * β) * r)) =
        (a * β) ^ (-(d - 1 : ℕ) : ℤ) *
          ∫ r in Ioi (0 : ℝ), ((a * β) * r) ^ (d - 1) / (z⁻¹ * Real.exp ((a * β) * r) - q) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [planckDist_def, one_mul, mul_pow, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
      field_simp [(mul_pos ha hβ).ne']
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ y ^ (d - 1) / (z⁻¹ * Real.exp y - q)) 0 (mul_pos ha hβ)
    simp only [mul_zero, smul_eq_mul] at hsub
    rw [h1, hsub, ← mul_assoc]
    congr 1
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv_rev, mul_comm (a * β),
      ← pow_succ, Nat.sub_add_cancel hd]
  have hmain_eq :
      h * ((2 : ℝ) ^ d * ∫ x in Set.univ.pi (fun _ : Fin d ↦ Ioi (0 : ℝ)),
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 x‖)) =
        (L ^ d * solidAngle d / (c ^ d * h ^ (d - 1)) *
          ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp y - q)) / β ^ d := by
    rw [hposO, hrad, hchange, zpow_neg, zpow_natCast, mul_pow]
    have hhd : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [show a = c * h / L from rfl, div_pow, mul_pow, hhd]
    field_simp [hh.ne', hc.ne', hL.ne', hβ.ne']
  have hsum_eq :
      torusMasslessNumber d h c L q β z =
        h * ∑' k : Fin d → ℤ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖) := by
    rw [torusMasslessNumber_def]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [torusMasslessEigenvalue_def, planckDist_def, planckDist_def, one_mul]
    have harg : β * (c * (h / L) * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖) =
        a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ := by
      simp only [a]; ring
    rw [harg]
  rw [hsum_eq, ← hmain_eq, ← mul_sub, norm_mul, Real.norm_of_nonneg hh.le, Real.norm_eq_abs]
  have hbd := hdiff_bd β hβ
  have hsum_nn : 0 ≤ ∑' m : Fin (d - 1) → ℕ,
      planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin (d - 1) ↦ (m i : ℝ))‖) :=
    tsum_nonneg fun _ ↦
      (planckDist_pos hz zero_le_one (mul_nonneg (mul_pos ha hβ).le (norm_nonneg _))).le
  rw [Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg (zpow_nonneg hβ.le _)] at hC₀_bd
  have hC₀_bd' :
      ∑' m : Fin (d - 1) → ℕ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin (d - 1) ↦ (m i : ℝ))‖) ≤
        max C₀ 0 * ‖β ^ (-((d : ℤ) - 1))‖ := by
    refine hC₀_bd.trans ?_
    rw [Real.norm_of_nonneg (zpow_nonneg hβ.le _)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hβ.le _)
  calc
    h * |(∑' k : Fin d → ℤ,
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖)) -
        (2 : ℝ) ^ d * ∫ x in Set.univ.pi (fun _ : Fin d ↦ Ioi (0 : ℝ)),
          planckDist q 1 z (a * β * ‖WithLp.toLp 2 x‖)|
        ≤ h * ((2 : ℝ) ^ (d + 1) * (d : ℝ) *
            ∑' m : Fin (d - 1) → ℕ,
              planckDist q 1 z (a * β * ‖WithLp.toLp 2 (fun i : Fin (d - 1) ↦ (m i : ℝ))‖)) :=
          mul_le_mul_of_nonneg_left hbd hh.le
    _ ≤ h * ((2 : ℝ) ^ (d + 1) * (d : ℝ) * (max C₀ 0 * ‖β ^ (-((d : ℤ) - 1))‖)) := by gcongr
    _ = h * ((2 : ℝ) ^ (d + 1) * (d : ℝ) * max C₀ 0) * ‖β ^ (-((d : ℤ) - 1))‖ := by ring

/-- Section 5, Proposition `\ref{lere}` (L742–796): high-temperature $o(\beta^{-d})$ asymptotic
for the massless finite-volume torus spectral action $S_{\mathrm{Number}}(\beta)$. -/
theorem torusMasslessNumber_asymptotic {d : ℕ} (hd : 1 ≤ d) {h c L q z : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hL : 0 < L)
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (hz : IsAdmissibleActivity q 1 0 z) :
    (fun β : ℝ ↦
      torusMasslessNumber d h c L q β z -
        (L ^ d * solidAngle d / (c ^ d * h ^ (d - 1)) *
          ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (z⁻¹ * Real.exp y - q)) / β ^ d) =o[𝓝[>] 0]
      fun β : ℝ ↦ β ^ (-(d : ℤ)) := by
  have hO := torusMasslessNumber_isBigO_error hd hh hc hL hq0 hq1 hz
  have ho : (fun β : ℝ ↦ β ^ (-((d : ℤ) - 1))) =o[𝓝[>] 0] fun β : ℝ ↦ β ^ (-(d : ℤ)) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) h0
      exact False.elim ((zpow_pos hβ _).ne' h0)
    · have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
      refine hid.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
      rw [← zpow_sub₀ hβ.ne']
      simp
  exact hO.trans_isLittleO ho

end Papers.arxiv_2210_06395
