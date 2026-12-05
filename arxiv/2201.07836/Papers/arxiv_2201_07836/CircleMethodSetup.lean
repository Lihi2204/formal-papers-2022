module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Log-convexity and the
   overpartition function", arXiv:2201.07836, https://arxiv.org/abs/2201.07836, DOI:
   https://doi.org/10.1007/s11139-022-00578-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Overpartition.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import PaperLib.Combinatorics.Enumerative.HardyRamanujan.CircleMethod
import PaperLib.Combinatorics.Overpartition.GeneratingSeries
import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Generating Function, Dedekind-Eta Modular Inversion, and Minor-Arc Decay

This module sets up the analytic foundation under standard Lean axioms for the overpartition
circle-method estimate in Gargi Mukherjee, *Log-convexity and the overpartition function*
(`arXiv:2201.07836`): the generating-function Cauchy circle integral for
`Nat.Partition.overpartitionCount`, the exact Dedekind-eta modular inversion of
`overpartitionGenFun` on the right half-plane, tail estimates for `overpartitionModTail`, and
logarithmic minor-arc decay bounds.

## Main declarations

* `Papers.arxiv_2201_07836.overpartitionGenFun`,
  `Papers.arxiv_2201_07836.overpartitionGenFun_def`,
  `Papers.arxiv_2201_07836.continuous_overpartitionGenFun_line`: analytic generating function on
  $\{\Re z > 0\}$ and vertical-line continuity.
* `Papers.arxiv_2201_07836.overpartitionCount_eq_circle_integral_re`: Cauchy circle-integral
  representation of `Nat.Partition.overpartitionCount n`.
* `Papers.arxiv_2201_07836.overpartitionModTail`,
  `Papers.arxiv_2201_07836.overpartitionModTail_def`,
  `Papers.arxiv_2201_07836.overpartitionGenFun_modular_eq`,
  `Papers.arxiv_2201_07836.norm_overpartitionModTail_sub_one_le`: exact modular transformation
  and tail bound.
* `Papers.arxiv_2201_07836.norm_overpartitionGenFun_minor_le`,
  `Papers.arxiv_2201_07836.minor_arc_exponent_ge_mu_div_three`: minor-arc decay bound.

## Source correspondence

* `main.tex`: analytic setup supporting Section 2, Lemma 2.3.

## Formalization Notes

See `README.md#formalization-notes` for why Lemma 2.3's relative error bound is proved directly
via the circle method rather than the $N = 3$ Rademacher--Zuckerman truncation.
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Set
open scoped BigOperators Real PowerSeries

namespace Papers.arxiv_2201_07836

/-! ### Section 1: Analytic Generating Function and Cauchy Circle Integral -/

/-- Analytic generating function for overpartitions on $\Re(z) > 0$:
$G_{\overline{p}}(e^{-z}) = (-e^{-z}; e^{-z})_\infty / (e^{-z}; e^{-z})_\infty$. -/
noncomputable def overpartitionGenFun (z : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (Complex.exp (-2 * z)) (Complex.exp (-2 * z)) *
    ((TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z)))⁻¹) ^ 2

/-- Definitional equation for `overpartitionGenFun`. -/
theorem overpartitionGenFun_def (z : ℂ) :
    overpartitionGenFun z =
      TauCeti.qPochhammerInf (Complex.exp (-2 * z)) (Complex.exp (-2 * z)) *
        ((TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z)))⁻¹) ^ 2 := rfl

private lemma norm_cexp_neg_lt_one_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.exp (-z)‖ < 1 := by
  rw [Complex.norm_exp, neg_re, Real.exp_lt_one_iff]; linarith

private lemma qPochhammerInf_self_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1))
    (by simpa [pow_succ] using TauCeti.multipliable_one_sub_pow_mul hq q)]
  simp only [zero_add, pow_one]
  exact congrArg ((1 - q) * ·) (tprod_congr fun _ ↦ by ring)

private lemma qPochhammerInf_neg_self_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = ∏' n : ℕ, (1 + q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def, show (∏' n : ℕ, (1 + q ^ (n + 1))) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * (-1)) from tprod_congr fun _ ↦ by ring,
    TauCeti.tprod_one_sub_pow_mul_eq hq (-1), mul_neg, mul_one]

private lemma partitionSeries_eq_distincts_mul_expand_two :
    Nat.Partition.partitionSeries ℂ =
      Nat.Partition.distinctsSeries ℂ *
        PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℂ) := by
  have h2 : Nat.Partition.distinctsSeries ℂ * PowerSeries.pentagonalSeries ℂ =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℂ) :=
    Nat.Partition.distinctsSeries_mul_pentagonalSeries ℂ
  have h3 := congrArg (Nat.Partition.partitionSeries ℂ * ·) h2
  rw [← mul_assoc, mul_comm (Nat.Partition.partitionSeries ℂ) (Nat.Partition.distinctsSeries ℂ),
    mul_assoc, Nat.Partition.partitionSeries_mul_pentagonalSeries ℂ, mul_one] at h3
  have h4 := congrArg (· * PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℂ)) h3
  rw [mul_assoc, ← map_mul, Nat.Partition.pentagonalSeries_mul_partitionSeries ℂ, map_one,
    mul_one] at h4
  exact h4.symm

private lemma card_partition_eq_sum_antidiagonal_even (n : ℕ) :
    (Fintype.card (Nat.Partition n) : ℂ) = ∑ x ∈ Finset.antidiagonal n,
      ((Nat.Partition.distincts x.1).card : ℂ) *
        if 2 ∣ x.2 then (Fintype.card (Nat.Partition (x.2 / 2)) : ℂ) else 0 := by
  have hcoeff := congrArg (PowerSeries.coeff n) partitionSeries_eq_distincts_mul_expand_two
  rw [Nat.Partition.coeff_partitionSeries, PowerSeries.coeff_mul] at hcoeff
  refine hcoeff.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  congr 1
  · simp [Nat.Partition.coeff_distinctsSeries]
  · rw [PowerSeries.coeff_expand]
    split_ifs <;> simp [Nat.Partition.coeff_partitionSeries]

private lemma summable_norm_card_partition_mul_cexp {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Summable fun m : ℕ ↦
      ‖(Fintype.card (Nat.Partition m) : ℂ) *
        Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ m‖ := by
  have hS := (Nat.Partition.hasSum_boltzmannWeight_exp ht).summable
  have hS2 : Summable fun m : ℕ ↦ (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-t * m) := by
    have hsigma := hS.sigma' fun m ↦ (hasSum_fintype _).summable
    refine hsigma.congr fun m ↦ ?_
    simp [tsum_fintype]
  refine hS2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_exp]
  have hre : (-((t : ℂ) - Complex.I * (θ : ℂ))).re = -t := by simp
  rw [hre, ← Real.exp_nat_mul]
  exact le_of_eq (by congr 2; ring)

private lemma hasSum_card_partition_mul_cexp {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    HasSum (fun m : ℕ ↦ (Fintype.card (Nat.Partition m) : ℂ) *
        Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ m)
      (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
        (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹ := by
  let q : ℂ := Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))
  have hnorm_cexp : ∀ k : ℕ, ‖Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))‖ = 1 := fun k ↦ by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  let F : ℕ → (Σ m : ℕ, Nat.Partition m) → ℂ := fun M p ↦
    if p.1 < M then Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) else 0
  have hlim_int : Tendsto (fun M : ℕ ↦ ∫ p, F M p ∂Nat.Partition.boltzmannMeasure t) atTop
      (𝓝 (∫ p : Σ m : ℕ, Nat.Partition m,
        Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) ∂Nat.Partition.boltzmannMeasure t)) := by
    have : IsProbabilityMeasure (Nat.Partition.boltzmannMeasure t) :=
      Nat.Partition.isProbabilityMeasure_boltzmannMeasure ht
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (integrable_const 1)
      (fun M ↦ Eventually.of_forall fun p ↦ by
        dsimp only [F]; split_ifs <;> [exact (hnorm_cexp p.1).le; simp])
      (Eventually.of_forall fun p ↦ tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨p.1 + 1, fun M hM ↦ by
          dsimp only [F]; rw [ite_eq_left (by omega)]⟩))
  have hFM_eq : ∀ M : ℕ, ∫ p, F M p ∂Nat.Partition.boltzmannMeasure t =
      (Nat.Partition.boltzmannZ t : ℂ)⁻¹ *
        ∑ m ∈ Finset.range M, (Fintype.card (Nat.Partition m) : ℂ) * q ^ m := by
    have : IsProbabilityMeasure (Nat.Partition.boltzmannMeasure t) :=
      Nat.Partition.isProbabilityMeasure_boltzmannMeasure ht
    intro M; induction M with
    | zero => simp [F]
    | succ M ih =>
      have hsplit : ∀ p : Σ m : ℕ, Nat.Partition m, F (M + 1) p = F M p +
          Set.indicator {p | p.1 = M}
            (fun p ↦ Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ))) p := fun p ↦ by
        dsimp only [F, Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases hlt : p.1 < M
        · simp [hlt, show p.1 < M + 1 by omega, show p.1 ≠ M by omega]
        · by_cases heq : p.1 = M
          · simp [heq]
          · simp [hlt, show ¬ p.1 < M + 1 by omega, heq]
      have hbd : ∀ g : (Σ m : ℕ, Nat.Partition m) → ℂ, (∀ p, ‖g p‖ ≤ 1) →
          Integrable g (Nat.Partition.boltzmannMeasure t) := fun g hg ↦
        (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall hg)
      have hint1 : Integrable (F M) (Nat.Partition.boltzmannMeasure t) := hbd _ fun p ↦ by
        dsimp only [F]; split_ifs <;> [exact (hnorm_cexp p.1).le; simp]
      have hint2 : Integrable (Set.indicator {p : Σ m : ℕ, Nat.Partition m | p.1 = M}
          (fun p ↦ Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ))))
          (Nat.Partition.boltzmannMeasure t) := hbd _ fun p ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> [exact (hnorm_cexp p.1).le; simp]
      rw [show F (M + 1) = _ from funext hsplit, integral_add hint1 hint2, ih,
        integral_indicator MeasurableSet.of_discrete]
      have hset : ∫ p in {p : Σ m : ℕ, Nat.Partition m | p.1 = M},
          Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) ∂Nat.Partition.boltzmannMeasure t =
          (Nat.Partition.boltzmannZ t : ℂ)⁻¹ * ((Fintype.card (Nat.Partition M) : ℂ) * q ^ M) := by
        have hcongr : ∫ p in {p : Σ m : ℕ, Nat.Partition m | p.1 = M},
            Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) ∂Nat.Partition.boltzmannMeasure t =
            ∫ _ in {p : Σ m : ℕ, Nat.Partition m | p.1 = M},
              Complex.exp (Complex.I * (θ : ℂ) * (M : ℂ)) ∂Nat.Partition.boltzmannMeasure t :=
          setIntegral_congr_fun MeasurableSet.of_discrete fun p hp ↦ by
            rw [Set.mem_ofPred_eq] at hp; rw [hp]
        rw [hcongr, setIntegral_const, Complex.real_smul, measureReal_def,
          Nat.Partition.boltzmannMeasure_size_eq ht M,
          ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
            (Nat.Partition.boltzmannZ_pos ht).le)]
        dsimp only [q]; rw [← Complex.exp_nat_mul]; push_cast
        rw [mul_div_right_comm, div_eq_mul_inv, mul_assoc, ← Complex.exp_add,
          show -(t : ℂ) * (M : ℂ) + Complex.I * (θ : ℂ) * (M : ℂ) =
            (M : ℂ) * -((t : ℂ) - Complex.I * (θ : ℂ)) by ring]
        ring
      rw [hset, Finset.sum_range_succ, mul_add]
  rw [PaperLib.Nat.Partition.integral_exp_I_mul_size_boltzmannMeasure ht θ] at hlim_int
  have hZ : (Nat.Partition.boltzmannZ t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.Partition.boltzmannZ_pos ht).ne'
  have htend : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M,
      (Fintype.card (Nat.Partition m) : ℂ) * q ^ m) atTop (𝓝 ((TauCeti.qPochhammerInf q q)⁻¹)) := by
    have hmul := hlim_int.const_mul (Nat.Partition.boltzmannZ t : ℂ)
    rw [← mul_assoc, mul_inv_cancel₀ hZ, one_mul] at hmul
    exact hmul.congr fun M ↦ by rw [hFM_eq M, ← mul_assoc, mul_inv_cancel₀ hZ, one_mul]
  exact (hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_card_partition_mul_cexp ht θ)).mpr
    htend

private lemma hasSum_overpartitionCount_mul_cexp {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Summable (fun m : ℕ ↦ ‖(Nat.Partition.overpartitionCount m : ℂ) *
        Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ m‖) ∧
      HasSum (fun m : ℕ ↦ (Nat.Partition.overpartitionCount m : ℂ) *
          Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ m)
        (overpartitionGenFun ((t : ℂ) - Complex.I * (θ : ℂ))) := by
  let z : ℂ := (t : ℂ) - Complex.I * (θ : ℂ)
  let q : ℂ := Complex.exp (-z)
  have hq : ‖q‖ < 1 := norm_cexp_neg_lt_one_of_re_pos (by simp [z, ht])
  have hsumP := summable_norm_card_partition_mul_cexp ht θ
  have hhasP := hasSum_card_partition_mul_cexp ht θ
  have hsumD : Summable fun k : ℕ ↦ ‖((Nat.Partition.distincts k).card : ℂ) * q ^ k‖ :=
    hsumP.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_univ (Nat.Partition.distincts k)) (norm_nonneg _)
  have hq2_eq : q ^ 2 = Complex.exp (-(((2 * t : ℝ) : ℂ) - Complex.I * ((2 * θ : ℝ) : ℂ))) := by
    dsimp only [q, z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2z_eq : q ^ 2 = Complex.exp (-2 * z) := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let fExp : ℕ → ℂ := fun m ↦
    (if 2 ∣ m then (Fintype.card (Nat.Partition (m / 2)) : ℂ) else 0) * q ^ m
  have hinj2 : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
  have hfExp_out : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ 2 * k) → fExp m = 0 := fun m hm ↦ by
    dsimp only [fExp]; rw [ite_eq_right (fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩), zero_mul]
  have hfExp_even : ∀ k : ℕ, fExp (2 * k) = (Fintype.card (Nat.Partition k) : ℂ) * (q ^ 2) ^ k :=
    fun k ↦ by
      dsimp only [fExp]
      rw [ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos, pow_mul]
  have hsumExp : Summable fun m : ℕ ↦ ‖fExp m‖ :=
    (hinj2.summable_iff (fun m hm ↦ by simp [hfExp_out m hm])).mp <|
      (summable_norm_card_partition_mul_cexp (by positivity : 0 < 2 * t) (2 * θ)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [← hq2_eq, ← hfExp_even k]
  have hhasExp : HasSum fExp (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ := by
    refine (hinj2.hasSum_iff hfExp_out).mp ?_
    have hhasP2 := hasSum_card_partition_mul_cexp (by positivity : 0 < 2 * t) (2 * θ)
    rw [← hq2_eq] at hhasP2
    exact hhasP2.congr_fun fun k ↦ by dsimp only [Function.comp_apply]; exact hfExp_even k
  have hcauchy1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsumD hsumExp
  have hrhs1 : (∑' n : ℕ, ∑ x ∈ Finset.antidiagonal n,
      (((Nat.Partition.distincts x.1).card : ℂ) * q ^ x.1) * fExp x.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ := by
    rw [← hhasP.tsum_eq]; refine tsum_congr fun n ↦ ?_
    rw [card_partition_eq_sum_antidiagonal_even n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      dsimp only [fExp]; rw [← Finset.mem_antidiagonal.mp hx, pow_add]; ring
  rw [hhasExp.tsum_eq, hrhs1] at hcauchy1
  have hq2_lt : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hne_q2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2_lt hq2_lt
  have htsumD : (∑' k : ℕ, ((Nat.Partition.distincts k).card : ℂ) * q ^ k) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * (TauCeti.qPochhammerInf q q)⁻¹ := by
    calc (∑' k : ℕ, ((Nat.Partition.distincts k).card : ℂ) * q ^ k)
        = ((∑' k : ℕ, ((Nat.Partition.distincts k).card : ℂ) * q ^ k) *
            (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
          rw [mul_assoc, inv_mul_cancel₀ hne_q2, mul_one]
      _ = _ := by rw [hcauchy1, mul_comm]
  have hsumOP : Summable fun m : ℕ ↦ ‖(Nat.Partition.overpartitionCount m : ℂ) * q ^ m‖ :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hsumD hsumP).congr fun m ↦ by
      congr 1
      rw [Nat.Partition.overpartitionCount_eq_sum_antidiagonal, Nat.cast_sum, Finset.sum_mul]
      exact (Finset.sum_congr rfl fun x hx ↦ by
        rw [← Finset.mem_antidiagonal.mp hx, pow_add, Nat.cast_mul]; ring).symm
  have hprod2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsumD hsumP
  have hrhs2 : (∑' m : ℕ, ∑ x ∈ Finset.antidiagonal m,
      (((Nat.Partition.distincts x.1).card : ℂ) * q ^ x.1) *
        ((Fintype.card (Nat.Partition x.2) : ℂ) * q ^ x.2)) =
      ∑' m : ℕ, (Nat.Partition.overpartitionCount m : ℂ) * q ^ m := by
    refine tsum_congr fun m ↦ ?_
    rw [Nat.Partition.overpartitionCount_eq_sum_antidiagonal, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [← Finset.mem_antidiagonal.mp hx, pow_add, Nat.cast_mul]; ring
  rw [htsumD, hhasP.tsum_eq, hrhs2] at hprod2
  refine ⟨hsumOP, ?_⟩
  rw [show overpartitionGenFun z = (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      (TauCeti.qPochhammerInf q q)⁻¹) * (TauCeti.qPochhammerInf q q)⁻¹ by
      unfold overpartitionGenFun; rw [← h2z_eq]; ring, hprod2]
  exact hsumOP.of_norm.hasSum

private lemma integral_cexp_I_int_mul (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [two_mul]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := Complex.I * (m : ℂ)
    have hne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (θ : ℂ))) θ :=
      fun θ _ ↦ by
        simpa [mul_div_cancel_right₀ _ hne] using
          ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c).cexp.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← sub_div,
      show Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) by
        rw [Complex.ofReal_neg, mul_neg, Complex.exp_eq_exp_iff_exists_int]
        exact ⟨m, by dsimp [c]; ring⟩, sub_self, zero_div]

/-- Continuity of `overpartitionGenFun` along the vertical line $z = t - i\theta$ for $t > 0$. -/
theorem continuous_overpartitionGenFun_line {t : ℝ} (ht : 0 < t) :
    Continuous fun θ : ℝ ↦ overpartitionGenFun ((t : ℂ) - Complex.I * (θ : ℂ)) := by
  have h1 := PaperLib.Nat.Partition.continuous_inv_qPochhammerInf_cexp_neg_sub_I_mul ht
  have h2 : Continuous fun θ : ℝ ↦
      (TauCeti.qPochhammerInf
        (Complex.exp (-(((2 * t : ℝ) : ℂ) - Complex.I * ((2 * θ : ℝ) : ℂ))))
        (Complex.exp (-(((2 * t : ℝ) : ℂ) - Complex.I * ((2 * θ : ℝ) : ℂ)))))⁻¹ :=
    (PaperLib.Nat.Partition.continuous_inv_qPochhammerInf_cexp_neg_sub_I_mul
      (by positivity : 0 < 2 * t)).comp (continuous_const.mul continuous_id)
  have hne : ∀ θ : ℝ, (TauCeti.qPochhammerInf
      (Complex.exp (-(((2 * t : ℝ) : ℂ) - Complex.I * ((2 * θ : ℝ) : ℂ))))
      (Complex.exp (-(((2 * t : ℝ) : ℂ) - Complex.I * ((2 * θ : ℝ) : ℂ)))))⁻¹ ≠ 0 := fun θ ↦
    inv_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
      (norm_cexp_neg_lt_one_of_re_pos (by simp [ht]))
      (norm_cexp_neg_lt_one_of_re_pos (by simp [ht])))
  exact ((h2.inv₀ hne).congr fun θ ↦ by
    simp only [Pi.inv_apply, inv_inv]
    rw [show -(((2 * t : ℝ) : ℂ) - Complex.I * ((2 * θ : ℝ) : ℂ)) =
      -2 * ((t : ℂ) - Complex.I * (θ : ℂ)) by push_cast; ring]).mul (h1.pow 2)

private lemma overpartitionCount_eq_circle_integral {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (Nat.Partition.overpartitionCount n : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
          overpartitionGenFun ((t : ℂ) - Complex.I * (θ : ℂ)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsum0 := (hasSum_overpartitionCount_mul_cexp ht 0).1
  let B : ℝ := Real.exp (t * n) * ∑' m : ℕ, ‖(Nat.Partition.overpartitionCount m : ℂ) *
    Complex.exp (-((t : ℂ) - Complex.I * ((0 : ℝ) : ℂ))) ^ m‖
  let S : ℕ → ℝ → ℂ := fun M θ ↦ Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
    ∑ m ∈ Finset.range M, (Nat.Partition.overpartitionCount m : ℂ) *
      Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ m
  have hnorm_term : ∀ m : ℕ, ∀ θ : ℝ,
      ‖(Nat.Partition.overpartitionCount m : ℂ) *
        Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ m‖ =
      ‖(Nat.Partition.overpartitionCount m : ℂ) *
        Complex.exp (-((t : ℂ) - Complex.I * ((0 : ℝ) : ℂ))) ^ m‖ := fun m θ ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re]
  have hdom : ∀ M : ℕ, ∀ θ : ℝ, ‖S M θ‖ ≤ B := fun M θ ↦ by
    dsimp only [S, B]; rw [norm_mul, Complex.norm_exp]
    have hre : (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)).re = t * n := by simp [Complex.mul_re]
    rw [hre]; refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Real.exp_nonneg _)
    simp_rw [hnorm_term _ θ]; exact hsum0.sum_le_tsum (Finset.range M) fun _ _ ↦ norm_nonneg _
  have hlim : Tendsto (fun M : ℕ ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, S M θ) atTop
      (𝓝 (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
          overpartitionGenFun ((t : ℂ) - Complex.I * (θ : ℂ)))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun _ ↦ Continuous.aestronglyMeasurable (by dsimp only [S]; fun_prop))
      (integrableOn_const (hs := by simp)) (fun M ↦ Eventually.of_forall fun θ ↦ hdom M θ)
      (Eventually.of_forall fun θ ↦
        ((hasSum_overpartitionCount_mul_cexp ht θ).2.tendsto_sum_nat).const_mul _)
  have heval : ∀ M : ℕ, n < M →
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ θ in (-Real.pi)..Real.pi, S M θ) =
        (Nat.Partition.overpartitionCount n : ℂ) := fun M hM ↦ by
    dsimp only [S]; simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    have hterm : ∀ m : ℕ, (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
          ((Nat.Partition.overpartitionCount m : ℂ) *
            Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ m)) =
        if m = n then (2 * Real.pi : ℂ) * (Nat.Partition.overpartitionCount n : ℂ) else 0 :=
      fun m ↦ by
        have hrew : (fun θ : ℝ ↦ Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
              ((Nat.Partition.overpartitionCount m : ℂ) *
                Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))) ^ m)) =
            fun θ : ℝ ↦ ((Nat.Partition.overpartitionCount m : ℂ) *
                Complex.exp ((t : ℂ) * ((n : ℂ) - (m : ℂ)))) *
                Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          ext θ; rw [← Complex.exp_nat_mul]
          rw [show Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
              ((Nat.Partition.overpartitionCount m : ℂ) *
                Complex.exp ((m : ℂ) * -((t : ℂ) - Complex.I * (θ : ℂ)))) =
              (Nat.Partition.overpartitionCount m : ℂ) *
                (Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
                  Complex.exp ((m : ℂ) * -((t : ℂ) - Complex.I * (θ : ℂ)))) by ring,
            ← Complex.exp_add, show ((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ) +
              (m : ℂ) * -((t : ℂ) - Complex.I * (θ : ℂ)) = (t : ℂ) * ((n : ℂ) - (m : ℂ)) +
              Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) by push_cast; ring,
            Complex.exp_add]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_cexp_I_int_mul]
        by_cases hmn : m = n
        · subst hmn; simp [mul_comm]
        · simp [show ((m : ℤ) - (n : ℤ)) ≠ 0 by omega, hmn]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' (Finset.range M) n, ite_eq_left (Finset.mem_range.mpr hM), ← mul_assoc]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    rw [show ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (2 * Real.pi : ℂ) = 1 by
      push_cast; exact inv_mul_cancel₀ h2pi, one_mul]
  have htend_scaled : Tendsto (fun M : ℕ ↦
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (-Real.pi)..Real.pi, S M θ) atTop
      (𝓝 (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
          overpartitionGenFun ((t : ℂ) - Complex.I * (θ : ℂ)))) := by
    simpa only [intervalIntegral.integral_of_le hpi] using
      hlim.const_mul (((2 * Real.pi : ℝ)⁻¹ : ℂ))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) htend_scaled
  filter_upwards [eventually_gt_atTop n] with M hM; exact (heval M hM).symm

/-- Real Cauchy circle-integral formula for the overpartition count $\overline{p}(n)$ on the circle
of radius $e^{-t}$ ($t > 0$). -/
theorem overpartitionCount_eq_circle_integral_re {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (Nat.Partition.overpartitionCount n : ℝ) =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        (Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
          overpartitionGenFun ((t : ℂ) - Complex.I * (θ : ℂ))).re := by
  have hf_int : IntervalIntegrable (fun θ : ℝ ↦
      Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
        overpartitionGenFun ((t : ℂ) - Complex.I * (θ : ℂ))) volume (-Real.pi) Real.pi :=
    ((by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ))).mul
      (continuous_overpartitionGenFun_line ht)).intervalIntegrable _ _
  have hre := congrArg Complex.re (overpartitionCount_eq_circle_integral ht n)
  rwa [← Complex.ofReal_natCast, Complex.ofReal_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    ← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re hf_int] at hre

/-! ### Section 2: Exact Dedekind-Eta Modular Inversion of `overpartitionGenFun` -/

/-- Dual $q$-product factor arising from modular inversion of `overpartitionGenFun` at $z$. -/
noncomputable def overpartitionModTail (z : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z))
      (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z)) *
    ((TauCeti.qPochhammerInf (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z))
      (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹) ^ 2

/-- Definitional equation for `overpartitionModTail`. -/
theorem overpartitionModTail_def (z : ℂ) :
    overpartitionModTail z =
      TauCeti.qPochhammerInf (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z))
          (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z)) *
        ((TauCeti.qPochhammerInf (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z))
          (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹) ^ 2 := rfl

private lemma cpow_one_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [show z ^ ((1 : ℂ) / 2) = Complex.sqrt z by
    rw [Complex.sqrt, show (2⁻¹ : ℂ) = (1 : ℂ) / 2 by norm_num], Complex.sq_sqrt]

private lemma sq_cpow_one_half_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    (u ^ 2) ^ ((1 : ℂ) / 2) = u := by
  have hsq : ((u ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 = u ^ 2 := cpow_one_half_sq (u ^ 2)
  have hmul : ((u ^ 2) ^ ((1 : ℂ) / 2) - u) * ((u ^ 2) ^ ((1 : ℂ) / 2) + u) = 0 := by
    linear_combination hsq
  have hre_nn : 0 ≤ ((u ^ 2) ^ ((1 : ℂ) / 2)).re := by
    rw [show (u ^ 2) ^ ((1 : ℂ) / 2) = Complex.sqrt (u ^ 2) by
      rw [Complex.sqrt, show (2⁻¹ : ℂ) = (1 : ℂ) / 2 by norm_num]]
    exact Complex.sqrt_re_nonneg (u ^ 2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp only [add_re, zero_re] at hre; linarith)

/-- Exact Dedekind-eta modular transformation of `overpartitionGenFun` on the open right half-plane
$\Re(z) > 0$. -/
theorem overpartitionGenFun_modular_eq {z : ℂ} (hz : 0 < z.re) :
    overpartitionGenFun z = (1 / 2 : ℂ) * (z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) *
      Complex.exp ((Real.pi : ℂ) ^ 2 / (4 * z)) * overpartitionModTail z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2z : 0 < (2 * z).re := by simpa using mul_pos two_pos hz
  have hmod1 := QSeries.inv_qPochhammerInf_cexp_neg_eq hz
  have hmod2 := QSeries.inv_qPochhammerInf_cexp_neg_eq h2z
  have h2z_div : (2 * z) / (2 * (Real.pi : ℂ)) = z / (Real.pi : ℂ) :=
    mul_div_mul_left z (Real.pi : ℂ) two_ne_zero
  have h4_div : -4 * (Real.pi : ℂ) ^ 2 / (2 * z) = -2 * (Real.pi : ℂ) ^ 2 / z := by
    field_simp [hz0]; ring
  have hpow2_ne : (z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h0, -⟩; exact div_ne_zero hz0 hpi h0
  have hmod2_inv : TauCeti.qPochhammerInf (Complex.exp (-2 * z)) (Complex.exp (-2 * z)) =
      (((z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2))⁻¹) *
        (Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 * z)) - (2 * z) / 24))⁻¹ *
        TauCeti.qPochhammerInf (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z))
          (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z)) := by
    have hinv := congrArg Inv.inv hmod2
    rw [show -(2 * z) = -2 * z by ring, h2z_div, h4_div, inv_inv, mul_inv, mul_inv,
      inv_inv] at hinv
    exact hinv
  have hsq1 : ((z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)) ^ 2 =
      (1 / 2 : ℂ) * ((z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2)) ^ 2 := by
    rw [cpow_one_half_sq, cpow_one_half_sq]; ring
  have hpref : (((z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2))⁻¹) *
      ((z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)) ^ 2 =
      (1 / 2 : ℂ) * (z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) := by
    rw [hsq1, sq]
    calc _ = (1 / 2 : ℂ) * ((((z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2))⁻¹ *
            (z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2)) * (z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hpow2_ne, one_mul]
  have hexp : (Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 * z)) - (2 * z) / 24))⁻¹ *
      (Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24)) ^ 2 =
      Complex.exp ((Real.pi : ℂ) ^ 2 / (4 * z)) := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hz0]; ring
  unfold overpartitionGenFun overpartitionModTail
  rw [hmod2_inv, hmod1]
  calc _ = ((((z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2))⁻¹) *
          ((z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)) ^ 2) *
        ((Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 * z)) - (2 * z) / 24))⁻¹ *
          (Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24)) ^ 2) *
        (TauCeti.qPochhammerInf (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z))
            (Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z)) *
          ((TauCeti.qPochhammerInf (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z))
            (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹) ^ 2) := by ring
    _ = _ := by rw [hpref, hexp]

private lemma norm_qPochhammerInf_self_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ‖TauCeti.qPochhammerInf w w - 1‖ ≤ 3 * ‖w‖ := by
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw (by norm_num)
  have h0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hp_diff : ‖TauCeti.qPochhammerInf w w - 1‖ ≤ Real.exp (‖w‖ / (1 - ‖w‖)) - 1 := by
    rw [qPochhammerInf_self_tprod hw1]
    simpa only [mul_one, norm_one] using TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hw1 (1 : ℂ)
  let y : ℝ := ‖w‖ / (1 - ‖w‖)
  have hy0 : 0 ≤ y := div_nonneg h0 (by linarith)
  have hy_mul : y ≤ (4 / 3 : ℝ) * ‖w‖ := by
    dsimp only [y]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hexp : Real.exp y - 1 ≤ 2 * y := by
    have h := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg hy0]; linarith : |y| ≤ 1)
    rw [abs_of_nonneg hy0] at h; exact (le_abs_self _).trans h
  exact hp_diff.trans (hexp.trans (by linarith))

/-- Quantitative linear bound on `overpartitionModTail z - 1` whenever
`‖exp(-2π²/z)‖ ≤ 1/8`. -/
theorem norm_overpartitionModTail_sub_one_le {z : ℂ}
    (hw : ‖Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z)‖ ≤ 1 / 8) :
    ‖overpartitionModTail z - 1‖ ≤ 6 * ‖Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z)‖ := by
  let w : ℂ := Complex.exp (-2 * (Real.pi : ℂ) ^ 2 / z)
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hw2_eq : Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z) = w ^ 2 := by
    dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw2_le : ‖w ^ 2‖ ≤ 1 / 8 * ‖w‖ := by
    rw [norm_pow, sq]; exact mul_le_mul_of_nonneg_right hw hw0
  let A : ℂ := TauCeti.qPochhammerInf w w
  let B : ℂ := (TauCeti.qPochhammerInf (w ^ 2) (w ^ 2))⁻¹
  have hA : ‖A - 1‖ ≤ 3 * ‖w‖ := norm_qPochhammerInf_self_sub_one_le (hw.trans (by norm_num))
  have hB : ‖B - 1‖ ≤ ‖w‖ :=
    (PaperLib.Nat.Partition.norm_inv_qPochhammerInf_sub_one_le
      (by nlinarith : ‖w ^ 2‖ ≤ 1 / 4)).trans (by linarith)
  have hB_norm : ‖B‖ ≤ 9 / 8 := by
    have htri := norm_sub_le (B - 1) (-1)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at htri; linarith
  have hB1_norm : ‖B + 1‖ ≤ 17 / 8 := by
    have htri := norm_add_le B 1; rw [norm_one] at htri; linarith
  have hB2_norm : ‖B ^ 2‖ ≤ 81 / 64 := by rw [norm_pow]; nlinarith [norm_nonneg B]
  unfold overpartitionModTail; rw [hw2_eq]
  change ‖A * B ^ 2 - 1‖ ≤ 6 * ‖w‖
  rw [show A * B ^ 2 - 1 = (A - 1) * B ^ 2 + (B + 1) * (B - 1) by ring]
  have h1 : ‖(A - 1) * B ^ 2‖ ≤ (243 / 64 : ℝ) * ‖w‖ := by
    rw [norm_mul]; exact (mul_le_mul hA hB2_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : ‖(B + 1) * (B - 1)‖ ≤ (17 / 8 : ℝ) * ‖w‖ := by
    rw [norm_mul]; exact mul_le_mul hB1_norm hB (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans (by linarith)

/-! ### Section 3: Minor-Arc Decay Bound -/

private lemma norm_one_add_div_one_sub_le {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(1 + w) / (1 - w)‖ ≤ ((1 + ‖w‖) / (1 - ‖w‖)) * Real.exp (2 * (w.re - ‖w‖)) := by
  let r : ℝ := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg w
  have hrC : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hw
  have h1w : 1 + w ≠ 0 := fun h ↦ by
    have h' : w = -1 := by linear_combination h
    rw [h', norm_neg, norm_one] at hw; exact lt_irrefl 1 hw
  have h2w : 1 - w ≠ 0 := fun h ↦ by
    have h' : w = 1 := by linear_combination -h
    rw [h', norm_one] at hw; exact lt_irrefl 1 hw
  have h1r : 1 + (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h2r : 1 - (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hnorm_w : ‖(1 + w) / (1 - w)‖ =
      Real.exp (Complex.log (1 + w) - Complex.log (1 - w)).re := by
    have hexp : Complex.exp (Complex.log (1 + w) - Complex.log (1 - w)) = (1 + w) / (1 - w) := by
      rw [Complex.exp_sub, Complex.exp_log h1w, Complex.exp_log h2w]
    rw [← hexp, Complex.norm_exp]
  have hnorm_r : (1 + r) / (1 - r) =
      Real.exp (Complex.log (1 + (r : ℂ)) - Complex.log (1 - (r : ℂ))).re := by
    have h := congrArg (‖·‖) (show Complex.exp (Complex.log (1 + (r : ℂ)) -
        Complex.log (1 - (r : ℂ))) = ((1 + r) / (1 - r) : ℝ) by
      rw [Complex.exp_sub, Complex.exp_log h1r, Complex.exp_log h2r]; push_cast; rfl)
    rw [Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))] at h
    exact h.symm
  rw [hnorm_w, hnorm_r, ← Real.exp_add, Real.exp_le_exp]
  let term : ℂ → ℕ → ℂ := fun z k ↦ (z ^ (k + 1) - (-z) ^ (k + 1)) / (k + 1 : ℂ)
  have hhas : ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun k : ℕ ↦ (term z k).re) (Complex.log (1 + z) - Complex.log (1 - z)).re := by
    intro z hz
    have hsub := (Complex.hasSum_taylorSeries_neg_log' hz).sub
      (Complex.hasSum_taylorSeries_neg_log' (by simpa using hz : ‖-z‖ < 1))
    refine ((Complex.reCLM.hasSum hsub).congr_fun fun k ↦ ?_).trans_eq ?_
    · dsimp only [term, Complex.reCLM_apply]; rw [sub_div]
    · simp [sub_eq_add_neg, add_comm]
  have hshift_w := (hasSum_nat_add_iff' 1).mpr (hhas w hw)
  have hshift_r := (hasSum_nat_add_iff' 1).mpr (hhas (r : ℂ) hrC)
  simp only [Finset.sum_range_one] at hshift_w hshift_r
  have h0_w : (term w 0).re = 2 * w.re := by dsimp only [term]; simp; ring
  have h0_r : (term (r : ℂ) 0).re = 2 * r := by dsimp only [term]; simp; ring
  have hle_tail : ∑' k : ℕ, (term w (k + 1)).re ≤ ∑' k : ℕ, (term (r : ℂ) (k + 1)).re := by
    refine hshift_w.summable.tsum_le_tsum (fun k ↦ ?_) hshift_r.summable
    have hcoef_eq : ∀ z : ℂ, term z (k + 1) =
        (((1 - (-1 : ℝ) ^ (k + 2)) / (k + 2 : ℝ) : ℝ) : ℂ) * z ^ (k + 2) := fun z ↦ by
      dsimp only [term]
      rw [show (-z) ^ (k + 1 + 1) = (-1 : ℂ) ^ (k + 2) * z ^ (k + 2) by
        rw [← mul_pow]; congr 1; ring]
      push_cast; ring
    rw [hcoef_eq w, hcoef_eq (r : ℂ), Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have h1_le : (-1 : ℝ) ^ (k + 2) ≤ 1 := by
      rcases Nat.even_or_odd (k + 2) with hev | hodd <;>
        [rw [hev.neg_one_pow]; (rw [hodd.neg_one_pow]; norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by positivity))
    calc (w ^ (k + 2)).re ≤ ‖w ^ (k + 2)‖ := Complex.re_le_norm _
      _ = r ^ (k + 2) := norm_pow w (k + 2)
      _ = (((r : ℂ) ^ (k + 2))).re := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  linarith [hshift_w.tsum_eq, hshift_r.tsum_eq]

private lemma overpartitionGenFun_eq_tprod_ratio {z : ℂ} (hz : 0 < z.re) :
    overpartitionGenFun z =
      ∏' m : ℕ, (1 + Complex.exp (-z) ^ (m + 1)) / (1 - Complex.exp (-z) ^ (m + 1)) := by
  let q : ℂ := Complex.exp (-z)
  have hq : ‖q‖ < 1 := norm_cexp_neg_lt_one_of_re_pos hz
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq2_eq : Complex.exp (-2 * z) = q ^ 2 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * (TauCeti.qPochhammerInf q q)⁻¹ := by
    have hodd_even : TauCeti.qPochhammerInf q q =
        TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
      simpa only [sq] using QCalculus.qPochhammerInf_eq_mul_even_odd q hq
    have hne_odd : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
    have hne_q2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hneg_eq : TauCeti.qPochhammerInf (-q) q = (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ :=
      QCalculus.qPochhammerInf_neg_eq_inv_odd hq
    rw [hneg_eq, hodd_even, mul_inv, mul_comm (TauCeti.qPochhammerInf q (q ^ 2))⁻¹,
      ← mul_assoc, mul_inv_cancel₀ hne_q2, one_mul]
  have hm_num : Multipliable fun m : ℕ ↦ 1 + q ^ (m + 1) := by
    simpa only [mul_neg, mul_one, sub_neg_eq_add] using TauCeti.multipliable_one_sub_pow_mul hq (-1)
  have hm_q : Multipliable fun m : ℕ ↦ 1 - q ^ (m + 1) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ)
  have hne0 : ∏' m : ℕ, (1 - q ^ (m + 1)) ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq
  have hm_den : Multipliable fun m : ℕ ↦ (1 - q ^ (m + 1))⁻¹ := hm_q.inv₀ hne0
  rw [show overpartitionGenFun z = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      (TauCeti.qPochhammerInf q q)⁻¹ * (TauCeti.qPochhammerInf q q)⁻¹ by
      unfold overpartitionGenFun; rw [hq2_eq, sq]; ring,
    ← h1, qPochhammerInf_neg_self_tprod hq, qPochhammerInf_self_tprod hq, ← hm_q.tprod_inv₀ hne0]
  exact (hm_num.tprod_mul hm_den).symm.trans (tprod_congr fun m ↦ by rw [div_eq_mul_inv])

private lemma geom_re_sub_real {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    (q / (1 - q)).re - r / (1 - r) =
      -(r * (1 + r) * (1 - Real.cos θ)) / ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ))) := by
  intro q
  have hq_re : q.re = r * Real.cos θ := by
    dsimp only [q]
    rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hq_im : q.im = r * Real.sin θ := by
    dsimp only [q]
    rw [Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hnsq : Complex.normSq (1 - q) = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    rw [Complex.normSq_apply]; simp only [sub_re, one_re, sub_im, one_im, zero_sub, hq_re, hq_im]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc (1 - r * Real.cos θ) * (1 - r * Real.cos θ) + -(r * Real.sin θ) * -(r * Real.sin θ)
        = 1 - 2 * r * Real.cos θ + r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by rw [hcs]; ring
  have hre : (q / (1 - q)).re = (r * Real.cos θ - r ^ 2) / Complex.normSq (1 - q) := by
    rw [div_eq_mul_inv, mul_re, Complex.inv_re, Complex.inv_im, sub_re, sub_im, one_re, one_im,
      hq_re, hq_im, zero_sub]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc r * Real.cos θ * ((1 - r * Real.cos θ) / Complex.normSq (1 - q)) -
          r * Real.sin θ * (-(-(r * Real.sin θ)) / Complex.normSq (1 - q))
        = (r * Real.cos θ - r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) /
            Complex.normSq (1 - q) := by ring
      _ = _ := by rw [hcs]; ring
  rw [hre, hnsq]
  have hden1 : (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) ≠ 0 := by
    have hv : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    positivity [sub_pos.mpr hr1]
  have hden2 : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  rw [div_sub_div _ _ hden1 hden2,
    div_eq_div_iff (mul_ne_zero hden1 hden2) (mul_ne_zero hden2 hden1)]
  ring

/-- Uniform minor-arc bound comparing the modulus of the overpartition generating function at
`t - i θ` (for `0 < δ ≤ |θ| ≤ π` and `t > 0`, with `r = e^{-t}`) against its value at `t`. -/
theorem norm_overpartitionGenFun_minor_le {t δ θ : ℝ} (ht : 0 < t)
    (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) (hθlo : δ ≤ |θ|) (hθhi : |θ| ≤ Real.pi) :
    let r : ℝ := Real.exp (-t)
    ‖overpartitionGenFun ((t : ℂ) - Complex.I * (θ : ℂ))‖ ≤
      ‖overpartitionGenFun (t : ℂ)‖ *
        Real.exp (-((2 * r * (1 + r) * (1 - Real.cos δ)) /
          ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos δ))))) := by
  intro r
  let z : ℂ := (t : ℂ) - Complex.I * (θ : ℂ)
  let q : ℂ := Complex.exp (-z)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have hrc : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr1
  have hq_eq : q = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp only [q, z, r]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hq_norm : ‖q‖ = r := by
    rw [hq_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp]
    simp [Complex.mul_re]
  have hq_lt : ‖q‖ < 1 := hq_norm.symm ▸ hr1
  have hz_re : 0 < z.re := by simp [z, ht]
  have ht_re : 0 < (t : ℂ).re := by simp [ht]
  rw [overpartitionGenFun_eq_tprod_ratio hz_re, overpartitionGenFun_eq_tprod_ratio ht_re]
  have hcexp_t : Complex.exp (-(t : ℂ)) = (r : ℂ) := by dsimp only [r]; push_cast; rfl
  simp_rw [hcexp_t]
  change ‖∏' m : ℕ, (1 + q ^ (m + 1)) / (1 - q ^ (m + 1))‖ ≤ _
  let facC : ℕ → ℂ := fun m ↦ (1 + q ^ (m + 1)) / (1 - q ^ (m + 1))
  let facR : ℕ → ℝ := fun m ↦ (1 + r ^ (m + 1)) / (1 - r ^ (m + 1))
  have hfacR_eq : ∀ m : ℕ, ‖((1 + (r : ℂ) ^ (m + 1)) / (1 - (r : ℂ) ^ (m + 1)))‖ = facR m := by
    intro m; have hrm : r ^ (m + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero m)
    rw [show (1 + (r : ℂ) ^ (m + 1)) / (1 - (r : ℂ) ^ (m + 1)) = (facR m : ℂ) by
      dsimp only [facR]; push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith))]
  have hfacR_nn : ∀ m : ℕ, 0 ≤ facR m := fun m ↦
    div_nonneg (by positivity) (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero m))).le
  have hm_R : Multipliable facR := by
    have hm1 : Multipliable fun m : ℕ ↦ 1 + r ^ (m + 1) := by
      simpa only [mul_neg, mul_one, sub_neg_eq_add] using
        TauCeti.multipliable_one_sub_pow_mul hr_norm (-1 : ℝ)
    have hm2 : Multipliable fun m : ℕ ↦ (1 - r ^ (m + 1))⁻¹ := by
      have hm_r : Multipliable fun m : ℕ ↦ 1 - r ^ (m + 1) := by
        simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hr_norm (1 : ℝ)
      have hne0 : ∏' m : ℕ, (1 - r ^ (m + 1)) ≠ 0 :=
        TauCeti.tprod_one_sub_pow_ne_zero hr_norm
      exact hm_r.inv₀ hne0
    exact (hm1.mul hm2).congr fun m ↦ by dsimp only [facR]; rw [div_eq_mul_inv]
  have hm_CR : Multipliable fun m : ℕ ↦ (1 + (r : ℂ) ^ (m + 1)) / (1 - (r : ℂ) ^ (m + 1)) := by
    have hm1 : Multipliable fun m : ℕ ↦ 1 + (r : ℂ) ^ (m + 1) := by
      simpa only [mul_neg, mul_one, sub_neg_eq_add] using
        TauCeti.multipliable_one_sub_pow_mul hrc (-1)
    have hm2 : Multipliable fun m : ℕ ↦ (1 - (r : ℂ) ^ (m + 1))⁻¹ := by
      have hm := TauCeti.multipliable_one_sub_pow_mul hrc (1 : ℂ)
      have hne0 : ∏' m : ℕ, (1 - (r : ℂ) ^ (m + 1)) ≠ 0 :=
        TauCeti.tprod_one_sub_pow_ne_zero hrc
      exact (hm.congr fun _ ↦ by rw [mul_one]).inv₀ hne0
    exact (hm1.mul hm2).congr fun m ↦ by rw [div_eq_mul_inv]
  have hnorm_rhs : ‖∏' m : ℕ, (1 + (r : ℂ) ^ (m + 1)) / (1 - (r : ℂ) ^ (m + 1))‖ =
      ∏' m : ℕ, facR m := by
    rw [hm_CR.norm_tprod]
    exact tprod_congr fun m ↦ hfacR_eq m
  have hm_C : Multipliable facC := by
    have hm1 : Multipliable fun m : ℕ ↦ 1 + q ^ (m + 1) := by
      simpa only [mul_neg, mul_one, sub_neg_eq_add] using
        TauCeti.multipliable_one_sub_pow_mul hq_lt (-1)
    have hm2 : Multipliable fun m : ℕ ↦ (1 - q ^ (m + 1))⁻¹ := by
      have hm := TauCeti.multipliable_one_sub_pow_mul hq_lt (1 : ℂ)
      have hne0 : ∏' m : ℕ, (1 - q ^ (m + 1)) ≠ 0 :=
        TauCeti.tprod_one_sub_pow_ne_zero hq_lt
      exact (hm.congr fun _ ↦ by rw [mul_one]).inv₀ hne0
    exact (hm1.mul hm2).congr fun m ↦ by dsimp only [facC]; rw [div_eq_mul_inv]
  rw [hnorm_rhs]
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, ‖facC m‖) atTop
      (𝓝 ‖∏' m : ℕ, facC m‖) := by
    rw [hm_C.norm_tprod]
    exact hm_C.norm.hasProd.tendsto_prod_nat
  have hlim_prodR : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, facR m) atTop
      (𝓝 (∏' m : ℕ, facR m)) :=
    hm_R.hasProd.tendsto_prod_nat
  have hgeom_q : HasSum (fun m : ℕ ↦ (q ^ (m + 1)).re) (q / (1 - q)).re := by
    have hg := (hasSum_geometric_of_norm_lt_one hq_lt).mul_left q
    rw [← div_eq_mul_inv] at hg
    exact (Complex.reCLM.hasSum hg).congr_fun fun m ↦ by simp [pow_succ']
  have hgeom_r : HasSum (fun m : ℕ ↦ r ^ (m + 1)) (r / (1 - r)) := by
    have hg := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r
    rw [← div_eq_mul_inv] at hg; exact hg.congr_fun fun m ↦ pow_succ' r m
  have hlim_exp : Tendsto (fun N : ℕ ↦
      Real.exp (2 * ∑ m ∈ Finset.range N, ((q ^ (m + 1)).re - r ^ (m + 1)))) atTop
      (𝓝 (Real.exp (2 * ((q / (1 - q)).re - r / (1 - r))))) :=
    (Real.continuous_exp.tendsto _).comp (((hgeom_q.sub hgeom_r).tendsto_sum_nat).const_mul 2)
  have hpt : ∀ N : ℕ, ∏ m ∈ Finset.range N, ‖facC m‖ ≤ (∏ m ∈ Finset.range N, facR m) *
      Real.exp (2 * ∑ m ∈ Finset.range N, ((q ^ (m + 1)).re - r ^ (m + 1))) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hqm : ‖q ^ (N + 1)‖ = r ^ (N + 1) := by rw [norm_pow, hq_norm]
      have hstep : ‖facC N‖ ≤ facR N * Real.exp (2 * ((q ^ (N + 1)).re - r ^ (N + 1))) := by
        simpa only [facC, facR, hqm] using norm_one_add_div_one_sub_le
          (hqm.trans_lt (pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero N)))
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ, mul_add,
        Real.exp_add]
      calc (∏ m ∈ Finset.range N, ‖facC m‖) * ‖facC N‖
          ≤ ((∏ m ∈ Finset.range N, facR m) * Real.exp (2 * ∑ m ∈ Finset.range N,
              ((q ^ (m + 1)).re - r ^ (m + 1)))) *
              (facR N * Real.exp (2 * ((q ^ (N + 1)).re - r ^ (N + 1)))) :=
            mul_le_mul ih hstep (norm_nonneg _)
              (mul_nonneg (Finset.prod_nonneg fun m _ ↦ hfacR_nn m) (Real.exp_nonneg _))
        _ = _ := by ring
  refine (le_of_tendsto_of_tendsto hlim_lhs (hlim_prodR.mul hlim_exp)
    (Eventually.of_forall hpt)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (tprod_nonneg hfacR_nn))
  rw [hq_eq, geom_re_sub_real hr0 hr1]
  have hcos_le : Real.cos θ ≤ Real.cos δ := by
    rw [← Real.cos_abs θ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, hδpi⟩ ⟨abs_nonneg θ, hθhi⟩ hθlo
  have hv_le : 1 - Real.cos δ ≤ 1 - Real.cos θ := by linarith
  have hv0 : 0 ≤ 1 - Real.cos δ := sub_nonneg.mpr (Real.cos_le_one δ)
  have hvθ : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hr_sub : 0 < 1 - r := sub_pos.mpr hr1
  have hsq_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos hr_sub
  have hden1 : 0 < (1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos δ)) := by positivity
  have hden2 : 0 < (1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ)) := by positivity
  rw [show 2 * (-(r * (1 + r) * (1 - Real.cos θ)) /
        ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ)))) =
      -((2 * r * (1 + r) * (1 - Real.cos θ)) /
        ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos θ)))) by ring,
    neg_le_neg_iff, div_le_div_iff₀ hden1 hden2]
  nlinarith [mul_le_mul_of_nonneg_left hv_le (mul_nonneg (by positivity : 0 ≤ 2 * r * (1 + r))
    (mul_nonneg hr_sub.le hsq_pos.le))]

private lemma coth_half_ge_two_div {t : ℝ} (ht : 0 < t) :
    2 / t ≤ (1 + Real.exp (-t)) / (1 - Real.exp (-t)) := by
  have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [div_le_div_iff₀ ht (sub_pos.mpr hr1)]
  suffices h : 0 ≤ (2 + t) * Real.exp (-t) - (2 - t) by linarith
  let f : ℝ → ℝ := fun x ↦ (2 + x) * Real.exp (-x) - (2 - x)
  have hderiv : ∀ x : ℝ, HasDerivAt f (1 - (1 + x) * Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 2
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 2
    exact ((h1.mul h2).sub h3).congr_deriv (by ring)
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt)
    fun x ↦ by
      rw [(hderiv x).deriv]
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm] at hmul; linarith
  have h0 := hmono ht.le; dsimp only [f] at h0; norm_num at h0; linarith

private lemma exp_add_exp_neg_sub_two_le {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 1 / 10) :
    (1 - Real.exp (-t)) ^ 2 / Real.exp (-t) ≤ (11 / 10 : ℝ) * t ^ 2 := by
  have hid : (1 - Real.exp (-t)) ^ 2 / Real.exp (-t) = Real.exp t + Real.exp (-t) - 2 := by
    have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [div_eq_iff (Real.exp_pos _).ne']; linear_combination -hmul
  rw [hid]
  let g : ℝ → ℝ := fun x ↦ (11 / 10 : ℝ) * x ^ 2 - (Real.exp x + Real.exp (-x) - 2)
  let g' : ℝ → ℝ := fun x ↦ (11 / 5 : ℝ) * x - (Real.exp x - Real.exp (-x))
  have hdg : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hm : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    exact (((hasDerivAt_pow 2 x).const_mul (11 / 10 : ℝ)).congr_deriv (by norm_num; ring)).sub
      (((Real.hasDerivAt_exp x).add hm).sub_const 2 |>.congr_deriv (by ring))
  have hdg' : ∀ x : ℝ, HasDerivAt g' ((11 / 5 : ℝ) - (Real.exp x + Real.exp (-x))) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (11 / 5 : ℝ) * y) (11 / 5 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (11 / 5 : ℝ)
    have hm : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    exact (h1.sub ((Real.hasDerivAt_exp x).sub hm)).congr_deriv (by ring)
  have hg'_mono : MonotoneOn g' (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun y _ ↦ (hdg' y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hdg' y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
        rw [interior_Icc] at hy; rw [(hdg' y).deriv]
        have hy2 : y ^ 2 ≤ 1 / 10 := (sq_le_sq.mpr (by
          rw [abs_of_nonneg hy.1.le, abs_of_nonneg ht0]; exact hy.2.le)).trans ht2
        have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy.1.le]; nlinarith
        have hb1 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hy1)
        have hb2 := (le_abs_self _).trans
          (Real.abs_exp_sub_one_sub_id_le (by simpa using hy1 : |-y| ≤ 1))
        simp only [neg_sq] at hb2; linarith
  have hg_mono : MonotoneOn g (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun y _ ↦ (hdg y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hdg y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
        rw [interior_Icc] at hy; rw [(hdg y).deriv]
        have h0y := hg'_mono ⟨le_rfl, ht0⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le
        dsimp only [g'] at h0y ⊢; norm_num at h0y; linarith
  have hgt := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp only [g] at hgt; norm_num at hgt; linarith

/-- For `n ≥ 25`, with `t = π / (2 √n)`, `δ = (12 / 5) t`, and `r = e^{-t}`, the minor-arc damping
exponent is bounded below by `π √n / 3`. -/
theorem minor_arc_exponent_ge_mu_div_three {n : ℕ} (hn : 25 ≤ n) :
    let t : ℝ := Real.pi / (2 * Real.sqrt n)
    let δ : ℝ := (12 / 5 : ℝ) * t
    let r : ℝ := Real.exp (-t)
    Real.pi * Real.sqrt n / 3 ≤ (2 * r * (1 + r) * (1 - Real.cos δ)) /
      ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos δ))) := by
  intro t δ r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht2_le : t ^ 2 ≤ 1 / 10 := by
    dsimp only [t]; rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, div_le_iff₀ (by positivity)]
    have hn25 : (25 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ2_le : δ ^ 2 ≤ 3 / 5 := by dsimp only [δ]; rw [mul_pow]; nlinarith
  have hδ_abs : |δ| ≤ 1 := by rw [abs_of_nonneg hδ_pos.le]; nlinarith
  have hv_ge : (27 / 5 : ℝ) * t ^ 2 ≤ 2 * (1 - Real.cos δ) := by
    have hcb := (le_abs_self _).trans (Real.cos_bound hδ_abs)
    rw [abs_of_nonneg hδ_pos.le] at hcb
    have h1 : (15 / 16 : ℝ) * δ ^ 2 ≤ 2 * (1 - Real.cos δ) := by
      have h4 : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      nlinarith [sq_nonneg δ]
    have h2 : (15 / 16 : ℝ) * δ ^ 2 = (27 / 5 : ℝ) * t ^ 2 := by dsimp only [δ]; ring
    linarith
  have hv_pos : 0 < 1 - Real.cos δ := by nlinarith [sq_pos_of_pos ht_pos]
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcoth := coth_half_ge_two_div ht_pos
  have hcosh := exp_add_exp_neg_sub_two_le ht_pos.le ht2_le
  have hratio_le : (1 - r) ^ 2 / (2 * r * (1 - Real.cos δ)) ≤ 11 / 54 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 - r) ^ 2 ≤ (11 / 10 : ℝ) * t ^ 2 * r := (div_le_iff₀ hr_pos).mp hcosh
    nlinarith
  have hrewrite : (2 * r * (1 + r) * (1 - Real.cos δ)) /
      ((1 - r) * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos δ))) =
      ((1 + r) / (1 - r)) / (1 + (1 - r) ^ 2 / (2 * r * (1 - Real.cos δ))) := by
    have hr1_ne : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
    have hrv_ne : 2 * r * (1 - Real.cos δ) ≠ 0 := by positivity
    field_simp [hr1_ne, hrv_ne]; ring
  rw [hrewrite]
  have hstep1 : (2 / t) / (1 + (11 / 54 : ℝ)) ≤
      ((1 + r) / (1 - r)) / (1 + (1 - r) ^ 2 / (2 * r * (1 - Real.cos δ))) :=
    div_le_div₀ (by positivity) hcoth (by positivity) (by linarith)
  refine le_trans ?_ hstep1
  dsimp only [t]
  have hsn_pos : 0 < Real.sqrt n := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [show (2 / (Real.pi / (2 * Real.sqrt n))) / (1 + (11 / 54 : ℝ)) =
      (216 / (65 * Real.pi ^ 2)) * (Real.pi * Real.sqrt n) by
    field_simp [hpi_pos.ne', hsn_pos.ne']; ring,
    show Real.pi * Real.sqrt n / 3 = (1 / 3 : ℝ) * (Real.pi * Real.sqrt n) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

end Papers.arxiv_2201_07836
