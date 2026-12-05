/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.MultiIndexCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Multi-Index Taylor Expansion on Closed Balls

This module establishes the multi-index Taylor formula with integral remainder on open balls
(`taylor_integral_ball`) and its boundary extension to positive-radius closed balls
(`taylor_integral_closedBall`) in `EuclideanSpace ℝ (Fin N)`.

## Main declarations

* `Papers.arxiv_2212_00413.taylor_integral_ball`: multi-index Taylor formula with integral
  remainder on `Metric.ball x₀ R`.
* `Papers.arxiv_2212_00413.taylor_integral_closedBall`: multi-index Taylor formula with integral
  remainder on `Metric.closedBall x₀ R` (`0 < R`), valid up to and including boundary points.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Sections 2 and 3
multi-index Taylor expansions used to derive Poisson-integral and Hölder estimates on
$\overline{B}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff Interval

variable {N : ℕ}

private theorem multiFactorial_mul_card_coordHist :
    ∀ {m : ℕ} (γ : Fin N → ℕ), multiOrder γ = m →
      multiFactorial γ * (Finset.univ.filter fun f : Fin m → Fin N ↦ coordHist f = γ).card =
        Nat.factorial m
  | 0, γ, hγ => by
    have hγ0 : γ = 0 := by
      ext i
      exact Finset.sum_eq_zero_iff.mp (by simpa [multiOrder_def] using hγ) i (Finset.mem_univ i)
    subst hγ0
    have hcard : (Finset.univ.filter fun f : Fin 0 → Fin N ↦ coordHist f = 0).card = 1 := by
      rw [Finset.filter_true_of_mem (fun f _ ↦ by ext i; simp [coordHist_def])]
      simp
    simpa using hcard
  | m + 1, γ, hγ => by
    have hcond : ∀ f : Fin (m + 1) → Fin N,
        coordHist f = γ ↔ 0 < γ (f 0) ∧
          coordHist (Fin.tail f) = Function.update γ (f 0) (γ (f 0) - 1) := by
      intro f
      have hcnt : ∀ i : Fin N,
          coordHist f i = coordHist (Fin.tail f) i + (if f 0 = i then 1 else 0) := by
        intro i
        simp only [coordHist_def]
        rw [← Finset.card_map (Fin.succEmb m)
          (s := Finset.univ.filter fun r : Fin m ↦ Fin.tail f r = i)]
        by_cases hf0 : f 0 = i
        · have heq : (Finset.univ.filter fun r : Fin (m + 1) ↦ f r = i) =
              insert 0 ((Finset.univ.filter fun r : Fin m ↦ Fin.tail f r = i).map
                (Fin.succEmb m)) := by
            ext r; refine Fin.cases ?_ (fun k ↦ ?_) r
            · simp [hf0]
            · simp_rw [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and]
              simp [Fin.tail]
          rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
          simp [hf0, add_comm]
        · have heq : (Finset.univ.filter fun r : Fin (m + 1) ↦ f r = i) =
              (Finset.univ.filter fun r : Fin m ↦ Fin.tail f r = i).map (Fin.succEmb m) := by
            ext r; refine Fin.cases ?_ (fun k ↦ ?_) r
            · simp [hf0]
            · simp_rw [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
              simp [Fin.tail]
          rw [heq, Finset.card_map]
          simp [hf0]
      constructor
      · intro heq
        have hpos : 0 < γ (f 0) := by
          have := congrFun heq (f 0)
          rw [hcnt (f 0)] at this
          simp only [↓reduceIte] at this
          omega
        refine ⟨hpos, ?_⟩
        ext i
        by_cases hi : i = f 0
        · subst hi
          have := congrFun heq (f 0)
          rw [hcnt (f 0)] at this
          simp only [↓reduceIte] at this
          simp only [Function.update_self]
          omega
        · have := congrFun heq i
          rw [hcnt i] at this
          simp only [Ne.symm hi, ↓reduceIte, add_zero] at this
          simp [Function.update_of_ne hi, this]
      · rintro ⟨hpos, htail⟩
        ext i
        rw [hcnt i]
        by_cases hi : i = f 0
        · subst hi
          have := congrFun htail (f 0)
          simp only [Function.update_self] at this
          rw [this]
          simp only [↓reduceIte]
          omega
        · have := congrFun htail i
          simp only [Function.update_of_ne hi] at this
          rw [this]
          simp [Ne.symm hi]
    have hcard : (Finset.univ.filter fun f : Fin (m + 1) → Fin N ↦ coordHist f = γ).card =
        ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ 0 < γ a),
          (Finset.univ.filter fun g : Fin m → Fin N ↦
            coordHist g = Function.update γ a (γ a - 1)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun f _ ↦ ⟨f 0, Fin.tail f⟩) ?_ ?_ ?_
      · intro f hf
        have hf' := (hcond f).mp (Finset.mem_filter.mp hf).2
        simp [hf'.1, hf'.2]
      · intro f₁ _ f₂ _ heq
        have h0 : f₁ 0 = f₂ 0 := congrArg Sigma.fst heq
        have ht : Fin.tail f₁ = Fin.tail f₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
        funext r; exact Fin.cases h0 (fun k ↦ congrFun ht k) r
      · rintro ⟨a, g⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        refine ⟨Fin.cons a g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond _).mpr ?_⟩, rfl⟩
        exact ⟨hmem.1, hmem.2⟩
    rw [hcard, Finset.mul_sum]
    have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin N ↦ 0 < γ a),
        multiFactorial γ * (Finset.univ.filter fun g : Fin m → Fin N ↦
          coordHist g = Function.update γ a (γ a - 1)).card = γ a * Nat.factorial m := by
      intro a ha
      have ha_pos : 0 < γ a := (Finset.mem_filter.mp ha).2
      let γ' := Function.update γ a (γ a - 1)
      have hord' : multiOrder γ' = m := by
        simp only [multiOrder_def, γ']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        have hsum : ∑ i ∈ Finset.univ.erase a, Function.update γ a (γ a - 1) i =
            ∑ i ∈ Finset.univ.erase a, γ i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [hsum]
        have hγa := Finset.add_sum_erase Finset.univ γ (Finset.mem_univ a)
        rw [← multiOrder_def, hγ] at hγa
        omega
      have hfac : multiFactorial γ = γ a * multiFactorial γ' := by
        simp only [multiFactorial_def, γ']
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase Finset.univ
            (fun i ↦ Nat.factorial (Function.update γ a (γ a - 1) i))
            (Finset.mem_univ a), Function.update_self]
        have hprod : ∏ i ∈ Finset.univ.erase a,
              Nat.factorial (Function.update γ a (γ a - 1) i) =
            ∏ i ∈ Finset.univ.erase a, Nat.factorial (γ i) :=
          Finset.prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hprod, ← mul_assoc, Nat.mul_factorial_pred ha_pos.ne']
      rw [hfac, mul_assoc, multiFactorial_mul_card_coordHist γ' hord']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_pos : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ 0 < γ a), γ a = m + 1 := by
      rw [← hγ, multiOrder_def,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ 0 < γ a)]
      have hz : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ 0 < γ a), γ a = 0 :=
        Finset.sum_eq_zero fun a ha ↦
          Nat.eq_zero_of_le_zero (by simpa using (Finset.mem_filter.mp ha).2)
      rw [hz, add_zero]
    rw [hsum_pos, Nat.factorial_succ]

private theorem inv_factorial_smul_iteratedFDeriv_eq_sum (m : ℕ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ m u x)
    (z : EuclideanSpace ℝ (Fin N)) :
    (Nat.factorial m : ℝ)⁻¹ • iteratedFDeriv ℝ m u x (fun _ ↦ z) =
      ∑ γ ∈ multiIndicesEq N m,
        (multiMonomial z γ / (multiFactorial γ : ℝ)) * multiDeriv γ u x := by
  rw [iteratedFDeriv_eq_multiIndexReconstruct hu, multiIndexReconstruct_apply]
  have hgroup : ∀ f : Fin m → Fin N,
      multiDeriv (coordHist f) u x * ∏ r : Fin m, z (f r) =
        multiMonomial z (coordHist f) * multiDeriv (coordHist f) u x := fun f ↦ by
    rw [prod_eq_multiMonomial_coordHist, mul_comm]
  simp_rw [hgroup]
  rw [← Finset.sum_fiberwise_of_maps_to (g := coordHist) (t := multiIndicesEq N m)
    (fun f _ ↦ mem_multiIndicesEq.mpr (multiOrder_coordHist f)), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [mem_multiIndicesEq] at hγ
  rw [Finset.sum_congr rfl (fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]),
    Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun f : Fin m → Fin N ↦ coordHist f = γ).card : ℝ) /
      (Nat.factorial m : ℝ) = (multiFactorial γ : ℝ)⁻¹ := by
    have hmul := congrArg (Nat.cast (R := ℝ)) (multiFactorial_mul_card_coordHist γ hγ)
    push_cast at hmul
    have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hf_ne : (multiFactorial γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_pos γ).ne'
    rw [div_eq_iff hm_ne, mul_comm, ← div_eq_mul_inv, eq_div_iff hf_ne, mul_comm]
    exact hmul
  calc (Nat.factorial m : ℝ)⁻¹ *
        (((Finset.univ.filter fun f : Fin m → Fin N ↦ coordHist f = γ).card : ℝ) *
          (multiMonomial z γ * multiDeriv γ u x))
      = multiMonomial z γ *
          (((Finset.univ.filter fun f : Fin m → Fin N ↦ coordHist f = γ).card : ℝ) /
            (Nat.factorial m : ℝ)) * multiDeriv γ u x := by ring
    _ = multiMonomial z γ / (multiFactorial γ : ℝ) * multiDeriv γ u x := by
        rw [hcard, div_eq_mul_inv]

/-- **Multi-index Taylor formula with integral remainder on an open ball.** -/
theorem taylor_integral_ball (k : ℕ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ x y : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hu : ContDiffOn ℝ (k + 1) u (Metric.ball x₀ R))
    (hx : x ∈ Metric.ball x₀ R) (hy : y ∈ Metric.ball x₀ R) :
    u y =
      ∑ γ ∈ multiIndicesLe N k,
        (multiMonomial (y - x) γ / (multiFactorial γ : ℝ)) * multiDeriv γ u x +
      (k + 1 : ℝ) * ∑ γ ∈ multiIndicesEq N (k + 1),
        (multiMonomial (y - x) γ / (multiFactorial γ : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ k * multiDeriv γ u (x + t • (y - x)) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (k + 1) u (x + t • (y - x)) := fun t ht ↦
    hu.contDiffAt (isOpen_ball.mem_nhds ((convex_ball x₀ R).add_smul_sub_mem hx hy ht))
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (x := x) (y := y - x) (n := k) hseg
  rw [add_sub_cancel] at htay
  have hsum : ∑ m ∈ Finset.range (k + 1),
      (Nat.factorial m : ℝ)⁻¹ • iteratedFDeriv ℝ m u x (fun _ ↦ y - x) =
      ∑ γ ∈ multiIndicesLe N k,
        (multiMonomial (y - x) γ / (multiFactorial γ : ℝ)) * multiDeriv γ u x := by
    rw [sum_multiIndicesLe_eq_sum_range]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : (m : ℕ∞ω) ≤ (k : ℕ∞ω) + 1 := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (Nat.le_succ k)
    have h0 : ContDiffAt ℝ m u x := by
      simpa using (hseg 0 (left_mem_Icc.mpr zero_le_one)).of_le hmk
    exact inv_factorial_smul_iteratedFDeriv_eq_sum m h0 (y - x)
  have hint_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) ^ k • iteratedFDeriv ℝ (k + 1) u (x + t • (y - x)) (fun _ ↦ y - x) =
        (Nat.factorial (k + 1) : ℝ) * ∑ γ ∈ multiIndicesEq N (k + 1),
          (multiMonomial (y - x) γ / (multiFactorial γ : ℝ)) *
            ((1 - t) ^ k * multiDeriv γ u (x + t • (y - x))) := by
    intro t ht
    have hfk : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hinv := inv_factorial_smul_iteratedFDeriv_eq_sum (k + 1) (hseg t ht) (y - x)
    rw [smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hfk] at hinv
    rw [smul_eq_mul, hinv, ← mul_assoc, mul_comm ((1 - t) ^ k), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    ring
  have hcont_seg : ∀ γ ∈ multiIndicesEq N (k + 1),
      ContinuousOn (fun t : ℝ ↦ (1 - t) ^ k * multiDeriv γ u (x + t • (y - x))) (Set.Icc 0 1) := by
    intro γ hγ
    have hγ' : (multiOrder γ : ℕ∞ω) ≤ (k : ℕ∞ω) + 1 := by
      rw [mem_multiIndicesEq.mp hγ]
      push_cast
      rfl
    refine ((continuous_const.sub continuous_id).pow k).continuousOn.mul ?_
    have hcont_u : ContinuousOn (fun z ↦ multiDeriv γ u z) (Metric.ball x₀ R) :=
      ((ContinuousMultilinearMap.apply ℝ _ ℝ (multiIndexTuple γ)).continuous.comp_continuousOn
        (hu.continuousOn_iteratedFDerivWithin hγ' isOpen_ball.uniqueDiffOn)).congr fun z hz ↦ by
        simp [multiDeriv_def, iteratedFDerivWithin_of_isOpen _ isOpen_ball hz]
    exact hcont_u.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun t ht ↦ (convex_ball x₀ R).add_smul_sub_mem hx hy ht
  have hint_fn : ∫ t in (0 : ℝ)..1,
      (1 - t) ^ k • iteratedFDeriv ℝ (k + 1) u (x + t • (y - x)) (fun _ ↦ y - x) =
      (Nat.factorial (k + 1) : ℝ) * ∑ γ ∈ multiIndicesEq N (k + 1),
        (multiMonomial (y - x) γ / (multiFactorial γ : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ k * multiDeriv γ u (x + t • (y - x)) := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ hint_eq t (by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht; exact ht)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · intro γ hγ
      exact (continuousOn_const.mul (hcont_seg γ hγ)).intervalIntegrable_of_Icc zero_le_one
  rw [htay, hsum, smul_eq_mul, hint_fn, ← mul_assoc, Nat.factorial_succ, Nat.cast_mul,
    mul_left_comm ((Nat.factorial k : ℝ)⁻¹), mul_assoc (↑(k + 1) : ℝ),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul,
    Nat.cast_add, Nat.cast_one]

/-- **Multi-index Taylor formula with integral remainder on a closed ball**, valid up to and
including boundary points (`x, y ∈ closedBall x₀ R`). -/
theorem taylor_integral_closedBall (k : ℕ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ x y : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ (k + 1) u (Metric.closedBall x₀ R))
    (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R) :
    u y =
      ∑ γ ∈ multiIndicesLe N k,
        (multiMonomial (y - x) γ / (multiFactorial γ : ℝ)) *
          multiDerivWithin γ u (Metric.closedBall x₀ R) x +
      (k + 1 : ℝ) * ∑ γ ∈ multiIndicesEq N (k + 1),
        (multiMonomial (y - x) γ / (multiFactorial γ : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ k *
            multiDerivWithin γ u (Metric.closedBall x₀ R) (x + t • (y - x)) := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub this
  have hr_mem : ∀ n : ℕ, 0 < r n ∧ r n < 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · simp only [r, sub_pos]; rw [div_lt_one (by linarith)]; linarith
    · simp only [r, sub_lt_self_iff]; positivity
  let xSeq : ℕ → EuclideanSpace ℝ (Fin N) := fun n ↦ x₀ + r n • (x - x₀)
  let ySeq : ℕ → EuclideanSpace ℝ (Fin N) := fun n ↦ x₀ + r n • (y - x₀)
  have hx_ball : ∀ n, xSeq n ∈ Metric.ball x₀ R := fun n ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hr_mem n).1]
    have hx' : ‖x - x₀‖ ≤ R := by simpa [dist_eq_norm] using hx
    nlinarith [(hr_mem n).1, (hr_mem n).2, hx', norm_nonneg (x - x₀)]
  have hy_ball : ∀ n, ySeq n ∈ Metric.ball x₀ R := fun n ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hr_mem n).1]
    have hy' : ‖y - x₀‖ ≤ R := by simpa [dist_eq_norm] using hy
    nlinarith [(hr_mem n).1, (hr_mem n).2, hy', norm_nonneg (y - x₀)]
  have hx_lim : Tendsto xSeq atTop (𝓝 x) := by
    have h : Tendsto (fun n ↦ x₀ + r n • (x - x₀)) atTop (𝓝 (x₀ + (1 : ℝ) • (x - x₀))) :=
      tendsto_const_nhds.add (hr_lim.smul tendsto_const_nhds)
    simpa using h
  have hy_lim : Tendsto ySeq atTop (𝓝 y) := by
    have h : Tendsto (fun n ↦ x₀ + r n • (y - x₀)) atTop (𝓝 (x₀ + (1 : ℝ) • (y - x₀))) :=
      tendsto_const_nhds.add (hr_lim.smul tendsto_const_nhds)
    simpa using h
  have hLHS : Tendsto (fun n ↦ u (ySeq n)) atTop (𝓝 (u y)) :=
    (hu.continuousOn y hy).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hy_lim (Filter.Eventually.of_forall fun n ↦ ball_subset_closedBall (hy_ball n)))
  have hcont_md : ∀ γ ∈ multiIndicesLe N (k + 1),
      ContinuousOn (fun z ↦ multiDerivWithin γ u (Metric.closedBall x₀ R) z)
        (Metric.closedBall x₀ R) := fun γ hγ ↦
    continuousOn_multiDerivWithin γ (mem_multiIndicesLe.mp hγ) hR hu
  have hmon_lim : ∀ γ, Tendsto (fun n ↦ multiMonomial (ySeq n - xSeq n) γ) atTop
      (𝓝 (multiMonomial (y - x) γ)) := fun γ ↦ by
    simp_rw [multiMonomial_def]
    exact tendsto_finsetProd _ fun i _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).continuousAt.tendsto.comp
        (hy_lim.sub hx_lim)).pow _
  have hRHS1 : Tendsto (fun n ↦ ∑ γ ∈ multiIndicesLe N k,
      (multiMonomial (ySeq n - xSeq n) γ / (multiFactorial γ : ℝ)) *
        multiDeriv γ u (xSeq n)) atTop
      (𝓝 (∑ γ ∈ multiIndicesLe N k,
        (multiMonomial (y - x) γ / (multiFactorial γ : ℝ)) *
          multiDerivWithin γ u (Metric.closedBall x₀ R) x)) := by
    refine tendsto_finsetSum _ fun γ hγ ↦ ?_
    refine ((hmon_lim γ).div_const _).mul ?_
    have hcongr : (fun n ↦ multiDeriv γ u (xSeq n)) =
        (fun n ↦ multiDerivWithin γ u (Metric.closedBall x₀ R) (xSeq n)) :=
      funext fun n ↦ (multiDerivWithin_closedBall_eq_multiDeriv γ u (hx_ball n)).symm
    rw [hcongr]
    have hγ' : γ ∈ multiIndicesLe N (k + 1) :=
      mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp hγ).trans (Nat.le_succ k))
    exact ((hcont_md γ hγ') x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
        (Filter.Eventually.of_forall fun n ↦ ball_subset_closedBall (hx_ball n)))
  have hRHS2 : Tendsto (fun n ↦ (k + 1 : ℝ) * ∑ γ ∈ multiIndicesEq N (k + 1),
      (multiMonomial (ySeq n - xSeq n) γ / (multiFactorial γ : ℝ)) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ k * multiDeriv γ u (xSeq n + t • (ySeq n - xSeq n))) atTop
      (𝓝 ((k + 1 : ℝ) * ∑ γ ∈ multiIndicesEq N (k + 1),
        (multiMonomial (y - x) γ / (multiFactorial γ : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ k *
            multiDerivWithin γ u (Metric.closedBall x₀ R) (x + t • (y - x)))) := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun γ hγ ↦ ?_)
    refine ((hmon_lim γ).div_const _).mul ?_
    have hγ' : γ ∈ multiIndicesLe N (k + 1) :=
      mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp hγ).le
    have huc : UniformContinuousOn
        (fun z ↦ multiDerivWithin γ u (Metric.closedBall x₀ R) z) (Metric.closedBall x₀ R) :=
      (isCompact_closedBall x₀ R).uniformContinuousOn_of_continuous (hcont_md γ hγ')
    have hseg_unif : TendstoUniformlyOn
        (fun n t ↦ (1 - t) ^ k *
          multiDerivWithin γ u (Metric.closedBall x₀ R) (xSeq n + t • (ySeq n - xSeq n)))
        (fun t ↦ (1 - t) ^ k *
          multiDerivWithin γ u (Metric.closedBall x₀ R) (x + t • (y - x)))
        atTop (Set.Icc 0 1) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      have hrate : Tendsto (fun n ↦ (1 - r n) * (R + R)) atTop (𝓝 0) := by
        have hlim : Tendsto (fun n ↦ (1 - r n) * (R + R)) atTop (𝓝 ((1 - 1) * (R + R))) :=
          (tendsto_const_nhds.sub hr_lim).mul tendsto_const_nhds
        rwa [sub_self, zero_mul] at hlim
      filter_upwards [(tendsto_order.1 hrate).2 δ hδ] with n hn t ht
      have hp1 : x + t • (y - x) ∈ Metric.closedBall x₀ R :=
        (convex_closedBall x₀ R).add_smul_sub_mem hx hy ht
      have hp2 : xSeq n + t • (ySeq n - xSeq n) ∈ Metric.closedBall x₀ R :=
        (convex_closedBall x₀ R).add_smul_sub_mem (ball_subset_closedBall (hx_ball n))
          (ball_subset_closedBall (hy_ball n)) ht
      have hdist : dist (x + t • (y - x)) (xSeq n + t • (ySeq n - xSeq n)) < δ := by
        have hdiff : (x + t • (y - x)) - (xSeq n + t • (ySeq n - xSeq n)) =
            (1 - r n) • ((1 - t) • (x - x₀) + t • (y - x₀)) := by
          simp only [xSeq, ySeq]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hr_mem n).2.le)]
        have hnorm : ‖(1 - t) • (x - x₀) + t • (y - x₀)‖ ≤ R + R := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
            have hx' : ‖x - x₀‖ ≤ R := by simpa [dist_eq_norm] using hx
            simpa using mul_le_mul (by linarith [ht.1] : 1 - t ≤ 1) hx' (norm_nonneg _) zero_le_one
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            have hy' : ‖y - x₀‖ ≤ R := by simpa [dist_eq_norm] using hy
            simpa using mul_le_mul ht.2 hy' (norm_nonneg _) zero_le_one
        exact (mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr (hr_mem n).2.le)).trans_lt hn
      have hmd_lt := hδ_uc _ hp1 _ hp2 hdist
      have hpow : |(1 - t) ^ k| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k)]
        exact pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])
      rw [Real.dist_eq, ← mul_sub, abs_mul]
      calc |(1 - t) ^ k| * |multiDerivWithin γ u (Metric.closedBall x₀ R) (x + t • (y - x)) -
              multiDerivWithin γ u (Metric.closedBall x₀ R) (xSeq n + t • (ySeq n - xSeq n))|
          ≤ 1 * dist (multiDerivWithin γ u (Metric.closedBall x₀ R) (x + t • (y - x)))
              (multiDerivWithin γ u (Metric.closedBall x₀ R)
                (xSeq n + t • (ySeq n - xSeq n))) :=
            mul_le_mul hpow le_rfl (abs_nonneg _) zero_le_one
        _ < ε := by simpa using hmd_lt
    have hcongr_int : ∀ n,
        ∫ t in (0 : ℝ)..1, (1 - t) ^ k * multiDeriv γ u (xSeq n + t • (ySeq n - xSeq n)) =
          ∫ t in (0 : ℝ)..1, (1 - t) ^ k *
            multiDerivWithin γ u (Metric.closedBall x₀ R) (xSeq n + t • (ySeq n - xSeq n)) :=
      fun n ↦ intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [multiDerivWithin_closedBall_eq_multiDeriv γ u
          ((convex_ball x₀ R).add_smul_sub_mem (hx_ball n) (hy_ball n) ht)]
    simp_rw [hcongr_int]
    have hcont_n : ∀ n, ContinuousOn (fun t ↦ (1 - t) ^ k *
        multiDerivWithin γ u (Metric.closedBall x₀ R) (xSeq n + t • (ySeq n - xSeq n)))
        [[(0 : ℝ), 1]] := fun n ↦ by
      rw [Set.uIcc_of_le zero_le_one]
      refine ((continuous_const.sub continuous_id).pow k).continuousOn.mul ?_
      exact (hcont_md γ hγ').comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun t ht ↦ (convex_closedBall x₀ R).add_smul_sub_mem (ball_subset_closedBall (hx_ball n))
          (ball_subset_closedBall (hy_ball n)) ht
    exact (by simpa [Set.uIcc_of_le zero_le_one] using hseg_unif
      : TendstoUniformlyOn _ _ atTop [[(0 : ℝ), 1]]).tendsto_intervalIntegral_of_continuousOn
      (Filter.Eventually.of_forall hcont_n)
  have heq_n : ∀ n, u (ySeq n) =
      ∑ γ ∈ multiIndicesLe N k,
        (multiMonomial (ySeq n - xSeq n) γ / (multiFactorial γ : ℝ)) *
          multiDeriv γ u (xSeq n) +
      (k + 1 : ℝ) * ∑ γ ∈ multiIndicesEq N (k + 1),
        (multiMonomial (ySeq n - xSeq n) γ / (multiFactorial γ : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ k * multiDeriv γ u (xSeq n + t • (ySeq n - xSeq n)) :=
    fun n ↦ taylor_integral_ball k (hu.mono ball_subset_closedBall) (hx_ball n) (hy_ball n)
  exact tendsto_nhds_unique hLHS ((hRHS1.add hRHS2).congr'
    (Filter.Eventually.of_forall fun n ↦ (heq_n n).symm))

end Papers.arxiv_2212_00413
