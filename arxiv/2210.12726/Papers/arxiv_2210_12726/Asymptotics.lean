module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Ya-Qian Zheng, Xin-Bei Peng,
   "The statistical analysis for Sombor indices in a random polygonal chain networks",
   arXiv:2210.12726 (v1), https://arxiv.org/abs/2210.12726. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import Papers.arxiv_2210_12726.SpecialChains

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Normality of Sombor Indices in Random Polygonal Chains (`Section 6`)

This module formalizes Section 6 (`Theorem 6.1` and `Proposition 6.2`, Equations `(6.20)–(6.24)`)
of `arXiv:2210.12726v1` under standard Lean axioms:
* `Theorem 6.1` (`tendsto_sSup_binomial_sub_cdf_gaussianReal`): the De Moivre–Laplace normal
  approximation to the binomial distribution `Bin(m, q)` (`0 < q < 1`) in Kolmogorov distance,
  proved via the standardized i.i.d. Berry–Esseen inequality
  (`ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le`).
* `Proposition 6.2` (`tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal`, together
  with the four special-chain corollaries for `GPC_n`, `P_n`, `PPC_n`, and `COC_n`): uniform
  asymptotic normality of the standardized general Sombor index
  `(SO_a(G_n) - 𝔼[SO_a(G_n)]) / √Var(SO_a(G_n))` as `n → ∞` whenever `0 < p_1 < 1` and
  `A(a) ≠ 0` (handling both `A(a) > 0` and `A(a) < 0` via standard Gaussian symmetry
  `Φ(-x) = 1 - Φ(x)`).

## Main declarations

* `Papers.arxiv_2210_12726.tendsto_sSup_binomial_sub_cdf_gaussianReal` (`Theorem 6.1`).
* `Papers.arxiv_2210_12726.tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal`
  (`Proposition 6.2`, Eq. `(6.20)`).
* `Papers.arxiv_2210_12726.tendsto_sSup_generalSomborIndex_polyominoChain_sub_cdf_gaussianReal`
  (`Proposition 6.2`, Eq. `(6.21)`, `GPC_n`).
* `Papers.arxiv_2210_12726.tendsto_sSup_generalSomborIndex_pentachain_sub_cdf_gaussianReal`
  (`Proposition 6.2`, Eq. `(6.22)`, `P_n`).
* `Papers.arxiv_2210_12726.tendsto_sSup_generalSomborIndex_polyphenylChain_sub_cdf_gaussianReal`
  (`Proposition 6.2`, Eq. `(6.23)`, `PPC_n`).
* `Papers.arxiv_2210_12726.tendsto_sSup_generalSomborIndex_cyclooctaneChain_sub_cdf_gaussianReal`
  (`Proposition 6.2`, Eq. `(6.24)`, `COC_n`).

## Source correspondence

`test.tex` (`arXiv:2210.12726v1`), Section 6:
* Lines 676–681: `tendsto_sSup_binomial_sub_cdf_gaussianReal` (`Theorem 6.1`).
* Lines 687–717: `tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal` and its four
  special-chain corollaries (`Proposition 6.2`).

## Formalization notes

In `arXiv:2210.12726v1`, the display of `Theorem 6.1` states Bernoulli instead of `Bin(m, q)`,
omits `0 < q < 1`, misprints the denominator `np(1-p)` without a square root, and writes `+t^2/2`
instead of `-t^2/2` in the standard normal density; `Proposition 6.2` likewise writes `+t^2/2`
and requires `0 < p_1 < 1` and `A(a) ≠ 0` (`a ≠ 5/2`) so that `Var(SO_a(G_n)) > 0`.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2210_12726

/-! ### 1. De Moivre–Laplace Theorem (`Theorem 6.1`) -/

private lemma hasLaw_measureReal_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν : Measure α} {Z : Ω → α} (hZ : HasLaw Z ν μ)
    {s : Set α} (hs : MeasurableSet s) :
    μ.real (Z ⁻¹' s) = ν.real s := by
  rw [← hZ.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hZ.aemeasurable hs]

private lemma sSup_binomial_sub_cdf_gaussianReal_le (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      sSup (Set.range fun x : ℝ ↦
        |Bin(m, q).real {k : ℕ |
            ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x} -
          cdf (gaussianReal 0 1) x|) ≤ C / √(m : ℝ) := by
  let ρ : Measure ℕ := Ber((1 : ℕ), 0, q)
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let Y : ℕ → (ℕ → ℕ) → ℝ := fun j ω ↦ (ω j : ℝ)
  have hmp (j : ℕ) : MeasurePreserving (fun ω : ℕ → ℕ ↦ ω j) P₀ ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun Y P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℕ) ↦ (x : ℝ))
      fun _ ↦ Measurable.of_discrete
  have hident (j : ℕ) : IdentDistrib (Y j) (Y 0) P₀ P₀ :=
    (⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩ :
      IdentDistrib (fun ω : ℕ → ℕ ↦ ω j) (fun ω : ℕ → ℕ ↦ ω 0) P₀ P₀).comp
      Measurable.of_discrete
  have hY0_law : HasLaw (Y 0) Ber((1 : ℝ), 0, q) P₀ :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure q).comp (hmp 0).hasLaw
  have hmean0 : P₀[Y 0] = (q : ℝ) := by
    rw [hY0_law.integral_eq, integral_bernoulliMeasure]
    simp
  have hvar0 : Var[Y 0; P₀] = (q : ℝ) * (1 - (q : ℝ)) := by
    rw [hY0_law.variance_eq, variance_eq_integral (by fun_prop), integral_bernoulliMeasure]
    simp [integral_bernoulliMeasure]
    ring
  have hq_sub : 0 < 1 - (q : ℝ) := by linarith
  have hvar0_pos : 0 < Var[Y 0; P₀] := by rw [hvar0]; positivity
  have hint_ber : Integrable (fun x : ℝ ↦ |x| ^ 3) (Measure.map (Y 0) P₀) := by
    rw [hY0_law.map_eq]
    exact integrable_bernoulliMeasure (1 : ℝ) 0 q fun x ↦ |x| ^ 3
  have hint3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P₀ :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      hY0_law.aemeasurable).mp hint_ber
  refine ⟨27 * (∫ ω, |Y 0 ω - P₀[Y 0]| ^ 3 ∂P₀) / (√Var[Y 0; P₀]) ^ 3, fun m hm ↦ ?_⟩
  have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3 hvar0_pos hm
  have hind_nat : iIndepFun (fun i : Fin m ↦ fun ω : ℕ → ℕ ↦ ω i.1) P₀ :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℕ) ↦ x)
      fun _ ↦ Measurable.of_discrete).precomp Fin.val_injective
  have hsum_bin : HasLaw (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range m, ω j) Bin(m, q) P₀ := by
    have hfin := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_nat
      (fun i : Fin m ↦ (hmp i.1).hasLaw)
    simpa only [Fintype.card_fin, Fin.sum_univ_eq_sum_range] using hfin
  have hrange_eq : (Set.range fun x : ℝ ↦
      |Bin(m, q).real {k : ℕ |
          ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x} -
        cdf (gaussianReal 0 1) x|) =
      Set.range fun x : ℝ ↦
        |P₀.real {ω | (√Var[Y 0; P₀] * √(m : ℝ))⁻¹ *
          ∑ j ∈ Finset.range m, (Y j ω - P₀[Y 0]) ≤ x} - cdf (gaussianReal 0 1) x| := by
    congr 1; ext x; congr 1; congr 1
    have hpre := hasLaw_measureReal_preimage hsum_bin
      (s := {k : ℕ |
        ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x})
      .of_discrete
    rw [← hpre]
    congr 2; ext ω
    simp only [mem_preimage, mem_ofPred_eq, Y, hmean0, hvar0, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum]
    have hsqrt : √((q : ℝ) * (1 - (q : ℝ))) * √(m : ℝ) =
        √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [hsqrt, div_eq_inv_mul, mul_comm]
  rw [hrange_eq]
  refine hbe.trans_eq ?_
  ring

/-- **De Moivre–Laplace Normal Approximation (`Theorem 6.1`)**: for any sequence of binomial
random variables `X m ~ Bin(m, q)` with `0 < q < 1`, the standardized distribution
`(X m - m q) / √(m q (1 - q))` converges uniformly in Kolmogorov distance to the standard
normal distribution `gaussianReal 0 1` as `m → ∞`. -/
theorem tendsto_sSup_binomial_sub_cdf_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {X : ℕ → Ω → ℕ}
    (hX : ∀ m : ℕ, HasLaw (X m) Bin(m, q) P) :
    Tendsto (fun m : ℕ ↦
      sSup (Set.range fun x : ℝ ↦
        |P.real {ω |
            ((X m ω : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x} -
          cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := sSup_binomial_sub_cdf_gaussianReal_le q hq0 hq1
  have hlaw_eq (m : ℕ) :
      sSup (Set.range fun x : ℝ ↦
        |P.real {ω |
            ((X m ω : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x} -
          cdf (gaussianReal 0 1) x|) =
      sSup (Set.range fun x : ℝ ↦
        |Bin(m, q).real {k : ℕ |
            ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x} -
          cdf (gaussianReal 0 1) x|) := by
    apply congr_arg sSup
    apply congr_arg Set.range
    ext x
    apply congr_arg abs
    refine congr_arg (· - cdf (gaussianReal 0 1) x) ?_
    exact hasLaw_measureReal_preimage (hX m)
      (s := {k : ℕ |
        ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x})
      .of_discrete
  simp_rw [hlaw_eq]
  have hbound : ∀ᶠ m : ℕ in atTop,
      sSup (Set.range fun x : ℝ ↦
        |Bin(m, q).real {k : ℕ |
            ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x} -
          cdf (gaussianReal 0 1) x|) ≤ C / √(m : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact hC m hm
  have hnonneg : ∀ m : ℕ,
      0 ≤ sSup (Set.range fun x : ℝ ↦
        |Bin(m, q).real {k : ℕ |
            ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x} -
          cdf (gaussianReal 0 1) x|) := by
    intro m
    exact le_csSup_of_le (by
      refine ⟨2, ?_⟩
      rintro _ ⟨x, rfl⟩
      let s : Set ℕ := {k : ℕ |
        ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ x}
      have h1 : |Bin(m, q).real s - cdf (gaussianReal 0 1) x| ≤
          |Bin(m, q).real s| + |cdf (gaussianReal 0 1) x| := abs_sub _ _
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ _)] at h1
      have hs_le : Bin(m, q).real s ≤ 1 :=
        (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
      linarith [hs_le, cdf_le_one (gaussianReal 0 1) x]) ⟨0, rfl⟩ (abs_nonneg _)
  have hlim_zero : Tendsto (fun m : ℕ ↦ C / √(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
    (Eventually.of_forall hnonneg) hbound

/-! ### 2. Gaussian CDF Uniform Continuity and Sign-Reflected Binomial Bound -/

private lemma gaussianPDFReal_zero_one_le_one (t : ℝ) : gaussianPDFReal 0 1 t ≤ 1 := by
  rw [gaussianPDFReal]
  have hpi : (1 : ℝ) ≤ √(2 * π * ((1 : ℝ≥0) : ℝ)) := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    have := Real.pi_gt_three
    norm_num
    linarith
  have hinv : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (t - 0) ^ 2 := sq_nonneg _
    norm_num
    linarith
  calc (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(t - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
      ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

private lemma cdf_gaussianReal_zero_one_sub_le (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) (y - ε) ≤ ε := by
  have heq : cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) (y - ε) =
      ∫ t in (y - ε)..y, gaussianPDFReal 0 1 t := by
    rw [cdf_gaussianReal_eq 0 one_ne_zero y, cdf_gaussianReal_eq 0 one_ne_zero (y - ε),
      TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) (y - ε) y]
    ring
  rw [heq]
  have hcont : Continuous fun t : ℝ ↦ gaussianPDFReal 0 1 t := by
    unfold gaussianPDFReal
    fun_prop
  have hmono : (∫ t in (y - ε)..y, gaussianPDFReal 0 1 t) ≤ ∫ _ : ℝ in (y - ε)..y, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith : y - ε ≤ y)
      (hcont.intervalIntegrable _ _)
      intervalIntegrable_const (fun t _ ↦ gaussianPDFReal_zero_one_le_one t)
  have hconst : (∫ _ : ℝ in (y - ε)..y, (1 : ℝ)) = ε := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  exact hmono.trans_eq hconst

private lemma sSup_neg_binomial_sub_cdf_gaussianReal_le (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      sSup (Set.range fun x : ℝ ↦
        |Bin(m, q).real {k : ℕ |
            -(((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ≤ x} -
          cdf (gaussianReal 0 1) x|) ≤ C / √(m : ℝ) + 1 / (m : ℝ) := by
  obtain ⟨C, hC⟩ := sSup_binomial_sub_cdf_gaussianReal_le q hq0 hq1
  refine ⟨C, fun m hm ↦ ?_⟩
  let δ : ℝ := sSup (Set.range fun y : ℝ ↦
    |Bin(m, q).real {k : ℕ |
        ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ y} -
      cdf (gaussianReal 0 1) y|)
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |Bin(m, q).real {k : ℕ |
          ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ y} -
        cdf (gaussianReal 0 1) y|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, rfl⟩
    let s : Set ℕ := {k : ℕ |
      ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ y}
    have h1 := abs_sub (Bin(m, q).real s) (cdf (gaussianReal 0 1) y)
    rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ _)] at h1
    have hs_le : Bin(m, q).real s ≤ 1 :=
      (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
    linarith [hs_le, cdf_le_one (gaussianReal 0 1) y]
  have hδ_le (y : ℝ) :
      |Bin(m, q).real {k : ℕ |
          ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ y} -
        cdf (gaussianReal 0 1) y| ≤ δ :=
    le_csSup hbdd ⟨y, rfl⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  let Z : ℕ → ℝ := fun k ↦
    ((k : ℝ) - (m : ℝ) * (q : ℝ)) / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
  have hcompl : Bin(m, q).real {k : ℕ | -Z k ≤ x} = 1 - Bin(m, q).real {k : ℕ | Z k < -x} := by
    have hset : {k : ℕ | -Z k ≤ x} = {k : ℕ | Z k < -x}ᶜ := by
      ext k; simp only [mem_ofPred_eq, mem_compl_iff, not_lt]; constructor <;> intro h <;> linarith
    have huniv := probReal_univ (μ := Bin(m, q))
    rw [← Set.union_compl_self {k : ℕ | Z k < -x},
      measureReal_union disjoint_compl_right .of_discrete] at huniv
    rw [hset]
    linarith
  have hsymm : cdf (gaussianReal 0 1) x = 1 - cdf (gaussianReal 0 1) (-x) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg x]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hε_nonneg : 0 ≤ 1 / (m : ℝ) := by positivity
  have hmono_hi : Bin(m, q).real {k : ℕ | Z k < -x} ≤ Bin(m, q).real {k : ℕ | Z k ≤ -x} :=
    measureReal_mono fun k (hk : Z k < -x) ↦ le_of_lt hk
  have hmono_lo : Bin(m, q).real {k : ℕ | Z k ≤ -x - 1 / (m : ℝ)} ≤
      Bin(m, q).real {k : ℕ | Z k < -x} :=
    measureReal_mono fun k (hk : Z k ≤ -x - 1 / (m : ℝ)) ↦ by
      change Z k < -x; linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  have h1 := (abs_le.mp (hδ_le (-x))).2
  have h2 := (abs_le.mp (hδ_le (-x - 1 / (m : ℝ)))).1
  have h3 := cdf_gaussianReal_zero_one_sub_le (-x) hε_nonneg
  have hdiff : |Bin(m, q).real {k : ℕ | -Z k ≤ x} - cdf (gaussianReal 0 1) x| ≤
      δ + 1 / (m : ℝ) := by
    rw [hcompl, hsymm, abs_le]
    constructor <;> linarith
  have hC_m := hC m hm
  linarith

/-! ### 3. Asymptotic Normality of Sombor Indices in Random Polygonal Chains (`Proposition 6.2`) -/

/-- **Asymptotic Normality for Random Polygonal Chains (`Proposition 6.2`, Eq. `(6.20)`)**:
for any polygon size `l ≥ 4`, transition simplex `p : StdSimplex NNReal (Fin (l / 2))` with
non-degenerate type-1 probability `0 < p_1 < 1`, and parameter `a : ℝ` with `slopeCoeffA a ≠ 0`,
the standardized general Sombor index `(SO_a(PC_n) - 𝔼[SO_a(PC_n)]) / √Var(SO_a(PC_n))`
converges uniformly in Kolmogorov distance to the standard normal distribution `gaussianReal 0 1`
as `n → ∞`. -/
theorem tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal (l : ℕ) (hl : 4 ≤ l)
    (p : StdSimplex NNReal (Fin (l / 2)))
    (hp0 : 0 < (p.weights ⟨0, by omega⟩ : ℝ))
    (hp1 : (p.weights ⟨0, by omega⟩ : ℝ) < 1)
    (a : ℝ) (hA : slopeCoeffA a ≠ 0) :
    Tendsto (fun n : ℕ ↦
      sSup (Set.range fun x : ℝ ↦
        |(randomChainMeasure n p).real {ω |
            ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
              ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
                ∂randomChainMeasure n p) /
              √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
                randomChainMeasure n p] ≤ x} -
          cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) := by
  have : NeZero (l / 2) := ⟨by omega⟩
  let i₀ : Fin (l / 2) := ⟨0, by omega⟩
  let q : unitInterval := p.multinomialCellProbability i₀
  have hq_val : (q : ℝ) = (p.weights i₀ : ℝ) :=
    StdSimplex.coe_multinomialCellProbability p i₀
  have hq0 : 0 < (q : ℝ) := hq_val ▸ hp0
  have hq1 : (q : ℝ) < 1 := hq_val ▸ hp1
  have hq_sub : 0 < 1 - (q : ℝ) := by linarith
  have hstd_eq (n : ℕ) (hn : 3 ≤ n) (ω : Fin (n - 2) → Fin (l / 2)) :
      ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
        ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a ∂randomChainMeasure n p) /
        √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
          randomChainMeasure n p] =
      (slopeCoeffA a / |slopeCoeffA a|) *
        (((typeOneCount ω : ℝ) - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) /
          √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) := by
    rw [shiftedSomborIndex_polygonalChainGraph l n hl (by omega) ω a,
      integral_generalSomborIndex_randomChain_eq l n hl (by omega) p a,
      variance_generalSomborIndex_randomChain_eq l n hl (by omega) p a]
    have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum :
        (slopeCoeffA a * (typeCount ω i₀ : ℝ) + linearCoeffB l a * (n : ℝ) + constCoeffC a) -
        (((p.weights i₀ : ℝ) * slopeCoeffA a + linearCoeffB l a) * (n : ℝ) +
          (constCoeffC a - 2 * (p.weights i₀ : ℝ) * slopeCoeffA a)) =
        slopeCoeffA a * ((typeOneCount ω : ℝ) - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) := by
      have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hn2, hq_val, typeOneCount_def]
      dsimp [i₀]
      ring
    have hden : √((slopeCoeffA a) ^ 2 * ((n - 2 : ℕ) : ℝ) *
        (p.weights i₀ : ℝ) * (1 - (p.weights i₀ : ℝ))) =
        |slopeCoeffA a| * √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
      have hprod : (slopeCoeffA a) ^ 2 * ((n - 2 : ℕ) : ℝ) *
          (p.weights i₀ : ℝ) * (1 - (p.weights i₀ : ℝ)) =
          (slopeCoeffA a) ^ 2 * (((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
        rw [hq_val]; ring
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [hnum, hden]
    have habs_ne : |slopeCoeffA a| ≠ 0 := abs_ne_zero.mpr hA
    have hsq_ne : √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [habs_ne, hsq_ne]
  have hlaw_bin (n : ℕ) :
      HasLaw (fun ω : Fin (n - 2) → Fin (l / 2) ↦ typeOneCount ω)
        Bin(n - 2, q) (randomChainMeasure n p) :=
    hasLaw_typeOneCount_binomial n p
  rcases lt_or_gt_of_ne hA with hA_neg | hA_pos
  · obtain ⟨C, hC⟩ := sSup_neg_binomial_sub_cdf_gaussianReal_le q hq0 hq1
    have hsign : slopeCoeffA a / |slopeCoeffA a| = -1 := by
      rw [abs_of_neg hA_neg]; field_simp [hA]
    have hrew : ∀ᶠ n : ℕ in atTop,
        sSup (Set.range fun x : ℝ ↦
          |(randomChainMeasure n p).real {ω |
              ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
                ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
                  ∂randomChainMeasure n p) /
                √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
                  randomChainMeasure n p] ≤ x} -
            cdf (gaussianReal 0 1) x|) =
        sSup (Set.range fun x : ℝ ↦
          |Bin(n - 2, q).real {k : ℕ |
              -(((k : ℝ) - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) /
                √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ≤ x} -
            cdf (gaussianReal 0 1) x|) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      apply congr_arg sSup
      apply congr_arg Set.range
      ext x
      apply congr_arg abs
      refine congr_arg (· - cdf (gaussianReal 0 1) x) ?_
      have hset : {ω : Fin (n - 2) → Fin (l / 2) |
          ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
            ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
              ∂randomChainMeasure n p) /
            √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
              randomChainMeasure n p] ≤ x} =
          (fun ω ↦ typeOneCount ω) ⁻¹' {k : ℕ |
            -(((k : ℝ) - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) /
              √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ≤ x} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, hstd_eq n hn ω, hsign, neg_one_mul]
      rw [hset]
      exact hasLaw_measureReal_preimage (hlaw_bin n)
        (s := {k : ℕ |
          -(((k : ℝ) - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) /
            √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ≤ x})
        .of_discrete
    have hbound : ∀ᶠ n : ℕ in atTop,
        sSup (Set.range fun x : ℝ ↦
          |(randomChainMeasure n p).real {ω |
              ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
                ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
                  ∂randomChainMeasure n p) /
                √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
                  randomChainMeasure n p] ≤ x} -
            cdf (gaussianReal 0 1) x|) ≤
        C / √((n - 2 : ℕ) : ℝ) + 1 / ((n - 2 : ℕ) : ℝ) := by
      filter_upwards [hrew, eventually_ge_atTop 3] with n hn_eq hn
      rw [hn_eq]
      exact hC (n - 2) (by omega)
    have hnonneg : ∀ n : ℕ,
        0 ≤ sSup (Set.range fun x : ℝ ↦
          |(randomChainMeasure n p).real {ω |
              ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
                ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
                  ∂randomChainMeasure n p) /
                √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
                  randomChainMeasure n p] ≤ x} -
            cdf (gaussianReal 0 1) x|) := by
      intro n
      exact le_csSup_of_le (by
        refine ⟨2, ?_⟩
        rintro _ ⟨x, rfl⟩
        let s : Set (Fin (n - 2) → Fin (l / 2)) := {ω |
          ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
            ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
              ∂randomChainMeasure n p) /
            √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
              randomChainMeasure n p] ≤ x}
        have h1 := abs_sub ((randomChainMeasure n p).real s) (cdf (gaussianReal 0 1) x)
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ _)] at h1
        have hs_le : (randomChainMeasure n p).real s ≤ 1 :=
          (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
        linarith [hs_le, cdf_le_one (gaussianReal 0 1) x]) ⟨0, rfl⟩ (abs_nonneg _)
    have hsub : Tendsto (fun n : ℕ ↦ n - 2) atTop atTop := tendsto_sub_atTop_nat 2
    have hlim1 : Tendsto (fun n : ℕ ↦ C / √((n - 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hsub))
    have hlim2 : Tendsto (fun n : ℕ ↦ 1 / ((n - 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hsub)
    have hlim : Tendsto (fun n : ℕ ↦ C / √((n - 2 : ℕ) : ℝ) + 1 / ((n - 2 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      simpa using hlim1.add hlim2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall hnonneg) hbound
  · obtain ⟨C, hC⟩ := sSup_binomial_sub_cdf_gaussianReal_le q hq0 hq1
    have hsign : slopeCoeffA a / |slopeCoeffA a| = 1 := by
      rw [abs_of_pos hA_pos]; field_simp [hA]
    have hrew : ∀ᶠ n : ℕ in atTop,
        sSup (Set.range fun x : ℝ ↦
          |(randomChainMeasure n p).real {ω |
              ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
                ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
                  ∂randomChainMeasure n p) /
                √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
                  randomChainMeasure n p] ≤ x} -
            cdf (gaussianReal 0 1) x|) =
        sSup (Set.range fun x : ℝ ↦
          |Bin(n - 2, q).real {k : ℕ |
              (((k : ℝ) - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) /
                √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ≤ x} -
            cdf (gaussianReal 0 1) x|) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      apply congr_arg sSup
      apply congr_arg Set.range
      ext x
      apply congr_arg abs
      refine congr_arg (· - cdf (gaussianReal 0 1) x) ?_
      have hset : {ω : Fin (n - 2) → Fin (l / 2) |
          ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
            ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
              ∂randomChainMeasure n p) /
            √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
              randomChainMeasure n p] ≤ x} =
          (fun ω ↦ typeOneCount ω) ⁻¹' {k : ℕ |
            (((k : ℝ) - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) /
              √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ≤ x} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, hstd_eq n hn ω, hsign, one_mul]
      rw [hset]
      exact hasLaw_measureReal_preimage (hlaw_bin n)
        (s := {k : ℕ |
          (((k : ℝ) - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) /
            √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ≤ x})
        .of_discrete
    have hbound : ∀ᶠ n : ℕ in atTop,
        sSup (Set.range fun x : ℝ ↦
          |(randomChainMeasure n p).real {ω |
              ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
                ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
                  ∂randomChainMeasure n p) /
                √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
                  randomChainMeasure n p] ≤ x} -
            cdf (gaussianReal 0 1) x|) ≤
        C / √((n - 2 : ℕ) : ℝ) := by
      filter_upwards [hrew, eventually_ge_atTop 3] with n hn_eq hn
      rw [hn_eq]
      exact hC (n - 2) (by omega)
    have hnonneg : ∀ n : ℕ,
        0 ≤ sSup (Set.range fun x : ℝ ↦
          |(randomChainMeasure n p).real {ω |
              ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
                ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
                  ∂randomChainMeasure n p) /
                √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
                  randomChainMeasure n p] ≤ x} -
            cdf (gaussianReal 0 1) x|) := by
      intro n
      exact le_csSup_of_le (by
        refine ⟨2, ?_⟩
        rintro _ ⟨x, rfl⟩
        let s : Set (Fin (n - 2) → Fin (l / 2)) := {ω |
          ((polygonalChainGraph l n hl ω).shiftedSomborIndex a -
            ∫ ω', (polygonalChainGraph l n hl ω').shiftedSomborIndex a
              ∂randomChainMeasure n p) /
            √Var[fun ω' ↦ (polygonalChainGraph l n hl ω').shiftedSomborIndex a;
              randomChainMeasure n p] ≤ x}
        have h1 := abs_sub ((randomChainMeasure n p).real s) (cdf (gaussianReal 0 1) x)
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ _)] at h1
        have hs_le : (randomChainMeasure n p).real s ≤ 1 :=
          (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
        linarith [hs_le, cdf_le_one (gaussianReal 0 1) x]) ⟨0, rfl⟩ (abs_nonneg _)
    have hsub : Tendsto (fun n : ℕ ↦ n - 2) atTop atTop := tendsto_sub_atTop_nat 2
    have hlim : Tendsto (fun n : ℕ ↦ C / √((n - 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hsub))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall hnonneg) hbound

/-- **Asymptotic Normality for Random Generalized Polyomino Chains `GPC_n`
(`Proposition 6.2`, Eq. `(6.21)`)**. -/
theorem tendsto_sSup_generalSomborIndex_polyominoChain_sub_cdf_gaussianReal
    (p : StdSimplex NNReal (Fin 2)) (hp0 : 0 < (p.weights 0 : ℝ)) (hp1 : (p.weights 0 : ℝ) < 1)
    (a : ℝ) (hA : slopeCoeffA a ≠ 0) :
    Tendsto (fun n : ℕ ↦
      sSup (Set.range fun x : ℝ ↦
        |(randomChainMeasure n p).real {ω |
            ((polygonalChainGraph 4 n (by omega) ω).shiftedSomborIndex a -
              ∫ ω', (polygonalChainGraph 4 n (by omega) ω').shiftedSomborIndex a
                ∂randomChainMeasure n p) /
              √Var[fun ω' ↦ (polygonalChainGraph 4 n (by omega) ω').shiftedSomborIndex a;
                randomChainMeasure n p] ≤ x} -
          cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) :=
  tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal 4 (by omega) p hp0 hp1 a hA

/-- **Asymptotic Normality for Random Pentachains `P_n`
(`Proposition 6.2`, Eq. `(6.22)`)**. -/
theorem tendsto_sSup_generalSomborIndex_pentachain_sub_cdf_gaussianReal
    (p : StdSimplex NNReal (Fin 2)) (hp0 : 0 < (p.weights 0 : ℝ)) (hp1 : (p.weights 0 : ℝ) < 1)
    (a : ℝ) (hA : slopeCoeffA a ≠ 0) :
    Tendsto (fun n : ℕ ↦
      sSup (Set.range fun x : ℝ ↦
        |(randomChainMeasure n p).real {ω |
            ((polygonalChainGraph 5 n (by omega) ω).shiftedSomborIndex a -
              ∫ ω', (polygonalChainGraph 5 n (by omega) ω').shiftedSomborIndex a
                ∂randomChainMeasure n p) /
              √Var[fun ω' ↦ (polygonalChainGraph 5 n (by omega) ω').shiftedSomborIndex a;
                randomChainMeasure n p] ≤ x} -
          cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) :=
  tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal 5 (by omega) p hp0 hp1 a hA

/-- **Asymptotic Normality for Random Polyphenyl Chains `PPC_n`
(`Proposition 6.2`, Eq. `(6.23)`)**. -/
theorem tendsto_sSup_generalSomborIndex_polyphenylChain_sub_cdf_gaussianReal
    (p : StdSimplex NNReal (Fin 3)) (hp0 : 0 < (p.weights 0 : ℝ)) (hp1 : (p.weights 0 : ℝ) < 1)
    (a : ℝ) (hA : slopeCoeffA a ≠ 0) :
    Tendsto (fun n : ℕ ↦
      sSup (Set.range fun x : ℝ ↦
        |(randomChainMeasure n p).real {ω |
            ((polygonalChainGraph 6 n (by omega) ω).shiftedSomborIndex a -
              ∫ ω', (polygonalChainGraph 6 n (by omega) ω').shiftedSomborIndex a
                ∂randomChainMeasure n p) /
              √Var[fun ω' ↦ (polygonalChainGraph 6 n (by omega) ω').shiftedSomborIndex a;
                randomChainMeasure n p] ≤ x} -
          cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) :=
  tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal 6 (by omega) p hp0 hp1 a hA

/-- **Asymptotic Normality for Random Cyclooctane Chains `COC_n`
(`Proposition 6.2`, Eq. `(6.24)`)**. -/
theorem tendsto_sSup_generalSomborIndex_cyclooctaneChain_sub_cdf_gaussianReal
    (p : StdSimplex NNReal (Fin 4)) (hp0 : 0 < (p.weights 0 : ℝ)) (hp1 : (p.weights 0 : ℝ) < 1)
    (a : ℝ) (hA : slopeCoeffA a ≠ 0) :
    Tendsto (fun n : ℕ ↦
      sSup (Set.range fun x : ℝ ↦
        |(randomChainMeasure n p).real {ω |
            ((polygonalChainGraph 8 n (by omega) ω).shiftedSomborIndex a -
              ∫ ω', (polygonalChainGraph 8 n (by omega) ω').shiftedSomborIndex a
                ∂randomChainMeasure n p) /
              √Var[fun ω' ↦ (polygonalChainGraph 8 n (by omega) ω').shiftedSomborIndex a;
                randomChainMeasure n p] ≤ x} -
          cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) :=
  tendsto_sSup_generalSomborIndex_randomChain_sub_cdf_gaussianReal 8 (by omega) p hp0 hp1 a hA

end Papers.arxiv_2210_12726
