module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2212_01411.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.LFunctions.Mertens
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.SumPrimePow

/-!
# Pointwise Mollifier Approximation (Lemma 4)

This file establishes the Euler-product truncation estimates for the two-stage mollifier
`SelbergCLT.mollifier` and proves Lemma 4 of Asher Roberts
(`arXiv:2212.01411`), approximating `log ‖(mollifier K' T s)⁻¹‖` pointwise by the real part of the
truncated prime-power Dirichlet polynomial `SelbergCLT.primePowerSum` on `Re s = σ₀`.

## Main declarations

- `SelbergCLT.eventually_sum_primes_inv_paramY_le` and
  `SelbergCLT.eventually_sum_primes_inv_paramY_paramX_le`: Mertens reciprocal-sum bounds on the
  prime ranges `p ≤ Y` and `Y < p ≤ X`.
- `SelbergCLT.eulerTail`: elementary symmetric tail sum over subsets of `S` of cardinality `> L`,
  with `eulerTail_def`, `mollifier1_add_eulerTail`, `mollifier2_add_eulerTail`, and the Cauchy
  generating-function bound `exists_norm_eulerTail_le`.
- `SelbergCLT.eventually_abs_log_norm_mollifier_inv_sub_sum_neg_log_le` and
  `SelbergCLT.eventually_mollifier_approx_sigmaZero`: pointwise approximation of
  `log ‖(mollifier K' T s)⁻¹‖` by `∑_{p ≤ X} Re(-log(1 - p^{-s}))` and by `Re 𝒫_X(s)` when the
  complex prime sums are at most `9.5 log log T` and `9.5 log log log T`.
- `SelbergCLT.exists_abs_log_norm_mollifier_inv_sub_primePowerSum_le`: literal Lemma 4 pointwise
  approximation of `log ‖(mollifier K' T s)⁻¹‖` by `Re 𝒫_X(s)` up to `O((log log T)^{-80})` on
  `s.re = σ₀` when `K ≥ 85 K'`.

## Source correspondence
- Lemma :
  `SelbergCLT.exists_abs_log_norm_mollifier_inv_sub_primePowerSum_le`,
  `SelbergCLT.eventually_mollifier_approx_sigmaZero`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

noncomputable section

/-! ### Part 1: Mertens Reciprocal-Sum Bounds on `(0, Y]` and `(Y, X]` -/

private lemma sum_primes_inv_eq_primeSummatory_rat {x : ℝ} (hx : 0 ≤ x) :
    (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      TauCeti.primeSummatory ℚ (fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹) x := by
  rw [TauCeti.primeSummatory_apply]
  refine Finset.sum_nbij'
    (fun p ↦ if hp : p.Prime then
      (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
      else (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
        ⟨2, Nat.prime_two⟩)
    (fun v ↦ (Rat.HeightOneSpectrum.primesEquiv v).1) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hp_le, hp_prime⟩
    rw [dite_eq_left hp_prime, TauCeti.mem_normLE, Rat.HeightOneSpectrum.absNorm_asIdeal]
    have hgen : Rat.HeightOneSpectrum.natGenerator
        ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
          ⟨p, hp_prime⟩) = p :=
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp_prime⟩)
    rw [hgen]
    exact (Nat.le_floor_iff hx).1 (Finset.mem_Iic.1 hp_le)
  · intro v hv
    rw [TauCeti.mem_normLE, Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 ((Nat.le_floor_iff hx).2 hv),
      (Rat.HeightOneSpectrum.primesEquiv v).2⟩
  · intro p hp
    rcases Finset.mem_filter.1 hp with ⟨_, hp_prime⟩
    rw [dite_eq_left hp_prime]
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp_prime⟩)
  · intro v _
    have hprime : ((Rat.HeightOneSpectrum.primesEquiv v).1).Prime :=
      (Rat.HeightOneSpectrum.primesEquiv v).2
    rw [dite_eq_left hprime]
    exact Equiv.symm_apply_apply _ v
  · intro p hp
    rcases Finset.mem_filter.1 hp with ⟨_, hp_prime⟩
    rw [dite_eq_left hp_prime, Rat.HeightOneSpectrum.absNorm_asIdeal, one_div]
    have hgen : Rat.HeightOneSpectrum.natGenerator
        ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
          ⟨p, hp_prime⟩) = p :=
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp_prime⟩)
    rw [hgen]

private lemma tendsto_sum_primes_inv_sub_log_log :
    Tendsto (fun x : ℝ ↦
        (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x))
      atTop (𝓝 (TauCeti.LFunctions.mertensConstant ℚ)) := by
  refine (TauCeti.LFunctions.tendsto_primeSummatory_inv_absNorm_sub_log_log ℚ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [sum_primes_inv_eq_primeSummatory_rat hx]

private lemma tendsto_paramY_atTop {K' : ℝ} (hK' : 0 < K') :
    Tendsto (paramY K') atTop atTop := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv : Tendsto (fun u : ℝ ↦ u / Real.log u) atTop atTop := by
    refine (Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.2
      ⟨h0, (eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦
        div_pos (Real.log_pos hu) (zero_lt_one.trans hu)⟩).congr fun u ↦ ?_
    simp [inv_div]
  have hlogY : Tendsto (fun T : ℝ ↦ Real.log (paramY K' T)) atTop atTop := by
    refine ((hinv.comp hlog).const_mul_atTop (inv_pos.2 hK')).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Function.comp_apply, log_paramY hT]; ring
  refine (Real.tendsto_exp_atTop.comp hlogY).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hYpos : 0 < paramY K' T := by rw [paramY_def]; exact Real.rpow_pos_of_pos hT _
  exact Real.exp_log hYpos

private lemma tendsto_paramX_atTop {K' : ℝ} (hK' : 0 < K') :
    Tendsto (paramX K') atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_paramY_atTop hK')
  filter_upwards [eventually_two_le_paramY_le_paramX hK'] with T hT using hT.2

/-- Eventually as `T → ∞`, for `K' > 0`, the prime-reciprocal sum up to `Y` satisfies
`∑_{p ≤ Y} 1 / p ≤ log log T`. -/
theorem eventually_sum_primes_inv_paramY_le {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop,
      ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
        Real.log (Real.log T) := by
  set B := TauCeti.LFunctions.mertensConstant ℚ
  have hmert := (tendsto_sum_primes_inv_sub_log_log.comp (tendsto_paramY_atTop hK')).eventually
    (gt_mem_nhds (show B < B + 1 by linarith))
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  filter_upwards [eventually_gt_atTop (1 : ℝ), hll.eventually_gt_atTop 0,
    eventually_two_le_paramY_le_paramX hK', hlll.eventually_gt_atTop (B + 1 - Real.log K'),
    hmert] with T hT1 hllpos ⟨h2Y, _⟩ hbig hm
  have hT : 0 < T := zero_lt_one.trans hT1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT1
  have hllY : Real.log (Real.log (paramY K' T)) =
      Real.log (Real.log T) - Real.log K' - Real.log (Real.log (Real.log T)) := by
    rw [log_paramY hT, Real.log_div hlogT_pos.ne' (mul_pos hK' hllpos).ne',
      Real.log_mul hK'.ne' hllpos.ne']
    ring
  dsimp only [Function.comp_apply] at hm
  linarith

private lemma primes_Iic_eq_union {Y X : ℝ} (h0Y : 0 ≤ Y) (hYX : Y ≤ X) :
    (Finset.Iic ⌊X⌋₊).filter Nat.Prime =
      ((Finset.Iic ⌊Y⌋₊).filter Nat.Prime) ∪
        (((Finset.Iic ⌊X⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ Y < (p : ℝ))) ∧
      Disjoint ((Finset.Iic ⌊Y⌋₊).filter Nat.Prime)
        (((Finset.Iic ⌊X⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ Y < (p : ℝ))) := by
  refine ⟨?_, ?_⟩
  · ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union]
    constructor
    · rintro ⟨hpX, hp⟩
      by_cases hle : (p : ℝ) ≤ Y
      · exact Or.inl ⟨(Nat.le_floor_iff h0Y).2 hle, hp⟩
      · exact Or.inr ⟨⟨hpX, hp⟩, not_le.1 hle⟩
    · rintro (⟨hpY, hp⟩ | ⟨⟨hpX, hp⟩, _⟩)
      · exact ⟨hpY.trans (Nat.floor_mono hYX), hp⟩
      · exact ⟨hpX, hp⟩
  · refine Finset.disjoint_left.2 fun _ h1 h2 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Iic] at h1 h2
    linarith [(Nat.le_floor_iff h0Y).1 h1.1, h2.2]

/-- Eventually as `T → ∞`, for `K' > 0`, the prime-reciprocal sum on `(Y, X]` satisfies
`∑_{Y < p ≤ X} 1 / p ≤ log log log T`. -/
theorem eventually_sum_primes_inv_paramY_paramX_le {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop,
      ∑ p ∈ ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
          (fun p : ℕ ↦ paramY K' T < (p : ℝ)), (1 : ℝ) / p ≤
        Real.log (Real.log (Real.log T)) := by
  set B := TauCeti.LFunctions.mertensConstant ℚ
  have hmX := (tendsto_sum_primes_inv_sub_log_log.comp (tendsto_paramX_atTop hK')).eventually
    (gt_mem_nhds (show B < B + 1 / 2 by linarith))
  have hmY := (tendsto_sum_primes_inv_sub_log_log.comp (tendsto_paramY_atTop hK')).eventually
    (lt_mem_nhds (show B - 1 / 2 < B by linarith))
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hllll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log (Real.log T)))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hll)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_log_log_log_pos,
    hll.eventually_gt_atTop 1, hllll.eventually_gt_atTop 1,
    eventually_two_le_paramY_le_paramX hK', hmX, hmY] with T hT1 hlll hll1 hllll1 ⟨h2Y, hYX⟩ hX hY
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hll0 : 0 < Real.log (Real.log T) := zero_lt_one.trans hll1
  obtain ⟨hsplit, hdisj⟩ := primes_Iic_eq_union (by linarith : 0 ≤ paramY K' T) hYX
  have hsub :
      (∑ p ∈ ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
          (fun p : ℕ ↦ paramY K' T < (p : ℝ)), (1 : ℝ) / p) =
        (∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
          (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p) := by
    have hun := Finset.sum_union hdisj (f := fun p : ℕ ↦ (1 : ℝ) / p)
    rw [← hsplit] at hun; linarith
  have hdiff : Real.log (Real.log (paramX K' T)) - Real.log (Real.log (paramY K' T)) =
      Real.log (Real.log (Real.log T)) - Real.log (Real.log (Real.log (Real.log T))) := by
    rw [log_paramX hT0, log_paramY hT0,
      Real.log_div hlogT.ne' (mul_pos hK' hlll).ne',
      Real.log_div hlogT.ne' (mul_pos hK' hll0).ne',
      Real.log_mul hK'.ne' hlll.ne', Real.log_mul hK'.ne' hll0.ne']
    ring
  dsimp only [Function.comp_apply] at hX hY
  linarith

/-! ### Part 2: Elementary Symmetric Tail Bound via Circle Orthogonality -/

/-- The Euler-product truncation tail over subsets `A ⊆ S` with `|A| > L`:
`∑_{A ⊆ S, |A| > L} (-1)^{|A|} ∏_{p ∈ A} p^{-s}`. -/
def eulerTail (S : Finset ℕ) (L : ℝ) (s : ℂ) : ℂ :=
  ∑ A ∈ S.powerset.filter (fun A ↦ L < (A.card : ℝ)),
    (-1 : ℂ) ^ A.card * ∏ p ∈ A, (p : ℂ) ^ (-s)

/-- Definitional unfolding of `SelbergCLT.eulerTail`. -/
theorem eulerTail_def (S : Finset ℕ) (L : ℝ) (s : ℂ) :
    eulerTail S L s =
      ∑ A ∈ S.powerset.filter (fun A ↦ L < (A.card : ℝ)),
        (-1 : ℂ) ^ A.card * ∏ p ∈ A, (p : ℂ) ^ (-s) := rfl

private lemma moebius_mul_cpow_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (s : ℂ) :
    (ArithmeticFunction.moebius (∏ p ∈ A, p) : ℂ) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s) =
      (-1 : ℂ) ^ A.card * ∏ p ∈ A, (p : ℂ) ^ (-s) := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons p B hpB ih =>
    have hp : p.Prime := hA p (Finset.mem_cons_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq ↦ hA q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ B, q) :=
      Nat.Coprime.prod_right fun q hqB ↦
        (Nat.coprime_primes hp (hB q hqB)).2 fun h ↦ hpB (h ▸ hqB)
    rw [Finset.prod_cons, Finset.card_cons, Finset.prod_cons]
    have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmu, ArithmeticFunction.moebius_apply_prime hp, Int.cast_mul, Int.cast_neg, Int.cast_one]
    have hcpow : ((p * ∏ q ∈ B, q : ℕ) : ℂ) ^ (-s) =
        (p : ℂ) ^ (-s) * ((∏ q ∈ B, q : ℕ) : ℂ) ^ (-s) := by
      simpa [Nat.cast_mul] using Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) (∏ q ∈ B, q)) (-s)
    rw [hcpow]
    calc ((-1 : ℂ) * (ArithmeticFunction.moebius (∏ q ∈ B, q) : ℂ)) *
          ((p : ℂ) ^ (-s) * ((∏ q ∈ B, q : ℕ) : ℂ) ^ (-s))
        = (-1 : ℂ) * (p : ℂ) ^ (-s) *
            ((ArithmeticFunction.moebius (∏ q ∈ B, q) : ℂ) *
              ((∏ q ∈ B, q : ℕ) : ℂ) ^ (-s)) := by ring
      _ = (-1 : ℂ) * (p : ℂ) ^ (-s) * ((-1 : ℂ) ^ B.card * ∏ q ∈ B, (q : ℂ) ^ (-s)) := by
            rw [ih hB]
      _ = (-1 : ℂ) ^ (B.card + 1) * ((p : ℂ) ^ (-s) * ∏ q ∈ B, (q : ℂ) ^ (-s)) := by
            rw [pow_succ]; ring

private lemma prod_one_sub_z_cpow (S : Finset ℕ) (z s : ℂ) :
    ∏ p ∈ S, (1 - z * (p : ℂ) ^ (-s)) =
      ∑ A ∈ S.powerset, ((-1 : ℂ) ^ A.card * ∏ p ∈ A, (p : ℂ) ^ (-s)) * z ^ A.card := by
  have heq : (∏ p ∈ S, (1 - z * (p : ℂ) ^ (-s))) = ∏ p ∈ S, (1 + (-z * (p : ℂ) ^ (-s))) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [heq, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hprod : (∏ p ∈ A, (-z * (p : ℂ) ^ (-s))) = (-z) ^ A.card * ∏ p ∈ A, (p : ℂ) ^ (-s) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hprod]
  have hneg : (-z) ^ A.card = (-1 : ℂ) ^ A.card * z ^ A.card := by
    rw [← mul_pow]; congr 1; ring
  rw [hneg]; ring

private lemma trunc_euler_sum_add_eulerTail (S : Finset ℕ) (L : ℝ) (s : ℂ) :
    (∑ A ∈ S.powerset.filter (fun A ↦ (A.card : ℝ) ≤ L),
        (-1 : ℂ) ^ A.card * ∏ p ∈ A, (p : ℂ) ^ (-s)) + eulerTail S L s =
      ∏ p ∈ S, (1 - (p : ℂ) ^ (-s)) := by
  have h1 := prod_one_sub_z_cpow S 1 s
  simp only [one_mul, one_pow, mul_one] at h1
  rw [h1, eulerTail_def]
  have hnot : S.powerset.filter (fun A ↦ L < (A.card : ℝ)) =
      S.powerset.filter (fun A ↦ ¬(A.card : ℝ) ≤ L) := by
    ext A; simp [not_le]
  rw [hnot, Finset.sum_filter_add_sum_filter_not]

private lemma sum_moebius_image_powerset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (L : ℝ) (s : ℂ) :
    (∑ n ∈ (S.powerset.filter (fun A ↦ (A.card : ℝ) ≤ L)).image (fun A ↦ ∏ p ∈ A, p),
        (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ A ∈ S.powerset.filter (fun A ↦ (A.card : ℝ) ≤ L),
        (-1 : ℂ) ^ A.card * ∏ p ∈ A, (p : ℂ) ^ (-s) := by
  have hinj : Set.InjOn (fun A : Finset ℕ ↦ ∏ p ∈ A, p)
      (S.powerset.filter (fun A ↦ (A.card : ℝ) ≤ L) : Set (Finset ℕ)) := by
    intro A₁ h₁ A₂ h₂ heq
    have h₁S := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).1
    have h₂S := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).1
    have hpf₁ : (∏ p ∈ A₁, p).primeFactors = A₁ :=
      Nat.primeFactors_prod fun p hp ↦ hS p (h₁S hp)
    have hpf₂ : (∏ p ∈ A₂, p).primeFactors = A₂ :=
      Nat.primeFactors_prod fun p hp ↦ hS p (h₂S hp)
    dsimp only at heq
    rw [← hpf₁, ← hpf₂, heq]
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAS := Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1
  exact moebius_mul_cpow_prod_primes (fun p hp ↦ hS p (hAS hp)) s

/-- Exact identity `M₁(s) + 𝓔₁(s) = ∏_{p ≤ Y} (1 - p^{-s})`. -/
theorem mollifier1_add_eulerTail (K' T : ℝ) (s : ℂ) :
    mollifier1 K' T s +
        eulerTail ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime)
          (100 * Real.log (Real.log T)) s =
      ∏ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 - (p : ℂ) ^ (-s)) := by
  rw [mollifier1_def, mollifierSupport1_def,
    sum_moebius_image_powerset (fun _ hp ↦ (Finset.mem_filter.1 hp).2),
    trunc_euler_sum_add_eulerTail]

/-- Exact identity `M₂(s) + 𝓔₂(s) = ∏_{Y < p ≤ X} (1 - p^{-s})`. -/
theorem mollifier2_add_eulerTail (K' T : ℝ) (s : ℂ) :
    mollifier2 K' T s +
        eulerTail (((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
            (fun p : ℕ ↦ paramY K' T < (p : ℝ)))
          (100 * Real.log (Real.log (Real.log T))) s =
      ∏ p ∈ ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
          (fun p : ℕ ↦ paramY K' T < (p : ℝ)), (1 - (p : ℂ) ^ (-s)) := by
  rw [mollifier2_def, mollifierSupport2_def,
    sum_moebius_image_powerset (fun _ hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2),
    trunc_euler_sum_add_eulerTail]

private lemma integral_exp_int_two_pi (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hne : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) /
            ((m : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * (t : ℂ) * Complex.I)
          ((m : ℂ) * Complex.I) θ := by
        simpa [mul_assoc, one_mul] using
          ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m : ℂ)).mul_const Complex.I
      exact (h1.cexp.div_const ((m : ℂ) * Complex.I)).congr_deriv (mul_div_cancel_right₀ _ hne)
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, sub_self]

private lemma poly_coeff_le_of_circle_bound {N : ℕ} {c : ℕ → ℂ} {R B : ℝ}
    (hR : 0 < R)
    (hcircle : ∀ θ : ℝ,
      ‖∑ j ∈ Finset.range (N + 1), c j * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j‖ ≤ B)
    {ℓ : ℕ} (hℓ : ℓ ∈ Finset.range (N + 1)) :
    ‖c ℓ‖ ≤ B * (R⁻¹) ^ ℓ := by
  let g : ℝ → ℂ := fun θ ↦
    (∑ j ∈ Finset.range (N + 1), c j * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j) *
      Complex.exp (-(ℓ : ℂ) * (θ : ℂ) * Complex.I)
  have hg_eq : ∀ θ : ℝ, g θ = ∑ j ∈ Finset.range (N + 1),
      c j * (R : ℂ) ^ j * Complex.exp ((((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    simp only [g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← Complex.exp_nat_mul]
    calc c j * ((R : ℂ) ^ j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I))) *
          Complex.exp (-(ℓ : ℂ) * (θ : ℂ) * Complex.I)
        = c j * (R : ℂ) ^ j * (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(ℓ : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = c j * (R : ℂ) ^ j *
            Complex.exp ((((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      c ℓ * (R : ℂ) ^ ℓ * (2 * Real.pi : ℂ) := by
    simp_rw [hg_eq]
    rw [intervalIntegral.integral_finsetSum]
    · trans ∑ j ∈ Finset.range (N + 1),
          c j * (R : ℂ) ^ j *
            (if ((j : ℤ) - (ℓ : ℤ)) = 0 then (2 * Real.pi : ℂ) else 0)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, integral_exp_int_two_pi]
      · have hterm : ∀ j ∈ Finset.range (N + 1),
            c j * (R : ℂ) ^ j * (if ((j : ℤ) - (ℓ : ℤ)) = 0 then (2 * Real.pi : ℂ) else 0) =
              if j = ℓ then c ℓ * (R : ℂ) ^ ℓ * (2 * Real.pi : ℂ) else 0 := by
          intro j _
          by_cases hj : j = ℓ
          · subst hj; simp
          · have hzne : (j : ℤ) - (ℓ : ℤ) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hj)
            simp [hj, hzne]
        rw [Finset.sum_congr rfl hterm,
          Finset.sum_ite_eq' _ _ (fun _ ↦ c ℓ * (R : ℂ) ^ ℓ * (2 * Real.pi : ℂ))]
        simp [hℓ]
    · intro j _; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hnorm_g : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g θ‖ ≤ B := by
    intro θ _
    simp only [g, norm_mul]
    have hexp : ‖Complex.exp (-(ℓ : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : -(ℓ : ℂ) * (θ : ℂ) * Complex.I = ((-(ℓ : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
    exact hcircle θ
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (C := B) fun θ hθ ↦ by
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
      exact hnorm_g θ hθ
  have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_of_nonneg Real.two_pi_pos.le]
  rw [hint_eq, sub_zero, abs_of_pos Real.two_pi_pos, norm_mul, norm_mul, norm_pow,
    Complex.norm_of_nonneg hR.le, h2pi_norm] at hbound
  have h1 : ‖c ℓ‖ * R ^ ℓ ≤ B := by
    nlinarith [Real.two_pi_pos]
  have hRpow : 0 < R ^ ℓ := pow_pos hR ℓ
  calc ‖c ℓ‖ = (‖c ℓ‖ * R ^ ℓ) * (R ^ ℓ)⁻¹ := by field_simp [hRpow.ne']
    _ ≤ B * (R ^ ℓ)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hRpow.le)
    _ = B * (R⁻¹) ^ ℓ := by rw [inv_pow]

private lemma norm_log_one_sub_cubic_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w) - (-w - w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 := by
  have hw1 : ‖-w‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_sub_logTaylor_le 2 hw1
  have htay : Complex.logTaylor 3 (-w) = -w - w ^ 2 / 2 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]; ring
  rw [sub_eq_add_neg (1 : ℂ) w]
  rw [htay, norm_neg] at h
  norm_num at h
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc ‖Complex.log (1 + -w) - (-w - w ^ 2 / 2)‖
      ≤ ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := h
    _ ≤ ‖w‖ ^ 3 * 2 / 3 := by gcongr
    _ ≤ ‖w‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg w) 3]

private lemma norm_prod_one_sub_circle_six_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) {z : ℂ} (hz : ‖z‖ = 6) :
    ‖∏ p ∈ S, (1 - z * (p : ℂ) ^ (-s))‖ ≤
      (7 : ℝ) ^ 145 * Real.exp (6 * 145 + 216 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) *
        Real.exp (6 * ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 18 * ∑ p ∈ S, (1 : ℝ) / p) := by
  let S_sm := S.filter (· ≤ 144)
  let S_bg := S.filter (fun p ↦ ¬p ≤ 144)
  have hsplit : (∏ p ∈ S, (1 - z * (p : ℂ) ^ (-s))) =
      (∏ p ∈ S_sm, (1 - z * (p : ℂ) ^ (-s))) * (∏ p ∈ S_bg, (1 - z * (p : ℂ) ^ (-s))) :=
    (Finset.prod_filter_mul_prod_filter_not S (· ≤ 144) _).symm
  rw [hsplit, norm_mul]
  have hcard_sm : S_sm.card ≤ 145 := by
    have hsub : S_sm ⊆ Finset.Iic 144 := fun p hp ↦ Finset.mem_Iic.2 (Finset.mem_filter.1 hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hnorm_cpow : ∀ p ∈ S, ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    intro p hp
    rw [Complex.norm_natCast_cpow_of_pos (hS p hp).pos, Complex.neg_re]
  have hcpow_le_one : ∀ p ∈ S, (p : ℝ) ^ (-s.re) ≤ 1 := by
    intro p hp
    exact Real.rpow_le_one_of_one_le_of_nonpos (mod_cast (hS p hp).one_le) (by linarith)
  have hsm_bound : ‖∏ p ∈ S_sm, (1 - z * (p : ℂ) ^ (-s))‖ ≤ (7 : ℝ) ^ 145 := by
    rw [norm_prod]
    calc ∏ p ∈ S_sm, ‖1 - z * (p : ℂ) ^ (-s)‖
        ≤ ∏ _p ∈ S_sm, (7 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
          have hpS := (Finset.mem_filter.1 hp).1
          calc ‖1 - z * (p : ℂ) ^ (-s)‖
              ≤ ‖(1 : ℂ)‖ + ‖z * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
            _ = 1 + 6 * (p : ℝ) ^ (-s.re) := by rw [norm_one, norm_mul, hz, hnorm_cpow p hpS]
            _ ≤ 1 + 6 * 1 := by linarith [hcpow_le_one p hpS]
            _ = 7 := by norm_num
      _ = (7 : ℝ) ^ S_sm.card := Finset.prod_const 7
      _ ≤ (7 : ℝ) ^ 145 := pow_le_pow_right₀ (by norm_num) hcard_sm
  have hw_half : ∀ p ∈ S_bg, ‖z * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpS, hp144⟩
    have hp_ge : (144 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_le.1 hp144).le
    rw [norm_mul, hz, hnorm_cpow p hpS]
    have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (144 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp_ge (by norm_num)
    have h144 : (144 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 12 := by
      have : (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hbg_prod : (∏ p ∈ S_bg, (1 - z * (p : ℂ) ^ (-s))) =
      Complex.exp (∑ p ∈ S_bg, Complex.log (1 - z * (p : ℂ) ^ (-s))) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    refine (Complex.exp_log ?_).symm
    intro h0
    have h1 : (1 : ℝ) = ‖z * (p : ℂ) ^ (-s)‖ := by
      have := sub_eq_zero.1 h0
      rw [← this, norm_one]
    linarith [hw_half p hp]
  have hsum_sm_norm : ‖∑ p ∈ S_sm, (p : ℂ) ^ (-s)‖ ≤ 145 := by
    calc ‖∑ p ∈ S_sm, (p : ℂ) ^ (-s)‖
        ≤ ∑ p ∈ S_sm, ‖(p : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S_sm, (1 : ℝ) := Finset.sum_le_sum fun p hp ↦ by
          rw [hnorm_cpow p (Finset.mem_filter.1 hp).1]
          exact hcpow_le_one p (Finset.mem_filter.1 hp).1
      _ = S_sm.card := by simp
      _ ≤ 145 := by exact_mod_cast hcard_sm
  have hsum_bg_norm : ‖∑ p ∈ S_bg, (p : ℂ) ^ (-s)‖ ≤ ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 145 := by
    have hsum_eq : (∑ p ∈ S_bg, (p : ℂ) ^ (-s)) =
        (∑ p ∈ S, (p : ℂ) ^ (-s)) - (∑ p ∈ S_sm, (p : ℂ) ^ (-s)) := by
      have hpart := Finset.sum_filter_add_sum_filter_not S (· ≤ 144) (fun p ↦ (p : ℂ) ^ (-s))
      exact eq_sub_of_add_eq' hpart
    rw [hsum_eq]
    exact (norm_sub_le _ _).trans (by linarith)
  have hre_bg : (∑ p ∈ S_bg, Complex.log (1 - z * (p : ℂ) ^ (-s))).re ≤
      6 * (‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 145) + 18 * (∑ p ∈ S, (1 : ℝ) / p) +
        216 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hdecomp : (∑ p ∈ S_bg, Complex.log (1 - z * (p : ℂ) ^ (-s))) =
        (-z * ∑ p ∈ S_bg, (p : ℂ) ^ (-s)) +
          (-(z ^ 2 / 2) * ∑ p ∈ S_bg, ((p : ℂ) ^ (-s)) ^ 2) +
          ∑ p ∈ S_bg,
            (Complex.log (1 - z * (p : ℂ) ^ (-s)) -
              (-(z * (p : ℂ) ^ (-s)) - (z * (p : ℂ) ^ (-s)) ^ 2 / 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hdecomp, Complex.add_re, Complex.add_re]
    have hterm1 : (-z * ∑ p ∈ S_bg, (p : ℂ) ^ (-s)).re ≤
        6 * (‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 145) := by
      calc (-z * ∑ p ∈ S_bg, (p : ℂ) ^ (-s)).re
          ≤ ‖-z * ∑ p ∈ S_bg, (p : ℂ) ^ (-s)‖ := Complex.re_le_norm _
        _ = 6 * ‖∑ p ∈ S_bg, (p : ℂ) ^ (-s)‖ := by rw [norm_mul, norm_neg, hz]
        _ ≤ 6 * (‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 145) := by linarith
    have hterm2 : (-(z ^ 2 / 2) * ∑ p ∈ S_bg, ((p : ℂ) ^ (-s)) ^ 2).re ≤
        18 * ∑ p ∈ S, (1 : ℝ) / p := by
      calc (-(z ^ 2 / 2) * ∑ p ∈ S_bg, ((p : ℂ) ^ (-s)) ^ 2).re
          ≤ ‖-(z ^ 2 / 2) * ∑ p ∈ S_bg, ((p : ℂ) ^ (-s)) ^ 2‖ := Complex.re_le_norm _
        _ = 18 * ‖∑ p ∈ S_bg, ((p : ℂ) ^ (-s)) ^ 2‖ := by
            rw [norm_mul, norm_neg, norm_div, norm_pow, hz]; norm_num
        _ ≤ 18 * ∑ p ∈ S_bg, ‖((p : ℂ) ^ (-s)) ^ 2‖ := by gcongr; exact norm_sum_le _ _
        _ ≤ 18 * ∑ p ∈ S_bg, (1 : ℝ) / p := by
            gcongr with p hp
            have hpS := (Finset.mem_filter.1 hp).1
            have hp_pos : (0 : ℝ) < p := mod_cast (hS p hpS).pos
            rw [norm_pow, hnorm_cpow p hpS, pow_two, ← Real.rpow_add hp_pos]
            calc (p : ℝ) ^ (-s.re + -s.re)
                ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (mod_cast (hS p hpS).one_le) (by linarith)
              _ = (1 : ℝ) / p := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 18 * ∑ p ∈ S, (1 : ℝ) / p := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
              fun _ _ _ ↦ by positivity
    have hterm3 : (∑ p ∈ S_bg,
          (Complex.log (1 - z * (p : ℂ) ^ (-s)) -
            (-(z * (p : ℂ) ^ (-s)) - (z * (p : ℂ) ^ (-s)) ^ 2 / 2))).re ≤
        216 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc (∑ p ∈ S_bg,
            (Complex.log (1 - z * (p : ℂ) ^ (-s)) -
              (-(z * (p : ℂ) ^ (-s)) - (z * (p : ℂ) ^ (-s)) ^ 2 / 2))).re
          ≤ ‖∑ p ∈ S_bg,
              (Complex.log (1 - z * (p : ℂ) ^ (-s)) -
                (-(z * (p : ℂ) ^ (-s)) - (z * (p : ℂ) ^ (-s)) ^ 2 / 2))‖ := Complex.re_le_norm _
        _ ≤ ∑ p ∈ S_bg, ‖z * (p : ℂ) ^ (-s)‖ ^ 3 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦
              norm_log_one_sub_cubic_le (hw_half p hp))
        _ ≤ ∑ p ∈ S_bg, 216 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpS := (Finset.mem_filter.1 hp).1
            have hp_pos : (0 : ℝ) < p := mod_cast (hS p hpS).pos
            rw [norm_mul, hz, hnorm_cpow p hpS, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 3,
              ← Real.rpow_mul hp_pos.le]
            have h6 : (6 : ℝ) ^ 3 = 216 := by norm_num
            rw [h6]
            gcongr
            · exact mod_cast (hS p hpS).one_le
            · linarith
        _ = 216 * ∑ p ∈ S_bg, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ 216 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            gcongr
            exact (Real.summable_nat_rpow.2 (by norm_num)).sum_le_tsum S_bg
              fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
    linarith
  have hbg_bound : ‖∏ p ∈ S_bg, (1 - z * (p : ℂ) ^ (-s))‖ ≤
      Real.exp (6 * 145 + 216 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) *
        Real.exp (6 * ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 18 * ∑ p ∈ S, (1 : ℝ) / p) := by
    rw [hbg_prod, Complex.norm_exp, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc ‖∏ p ∈ S_sm, (1 - z * (p : ℂ) ^ (-s))‖ * ‖∏ p ∈ S_bg, (1 - z * (p : ℂ) ^ (-s))‖
      ≤ (7 : ℝ) ^ 145 *
          (Real.exp (6 * 145 + 216 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) *
            Real.exp (6 * ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 18 * ∑ p ∈ S, (1 : ℝ) / p)) :=
        mul_le_mul hsm_bound hbg_bound (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- General Cauchy/Fourier generating-function bound on the Euler-product truncation tail
`eulerTail S L s`: there exists an absolute constant `C > 0` such that for any finite set `S` of
primes, any `s : ℂ` with `1 / 2 ≤ s.re`, and any `L ≥ 0`,
`‖eulerTail S L s‖ ≤ C * 6^{-L} * exp(6 ‖∑_{p ∈ S} p^{-s}‖ + 18 ∑_{p ∈ S} 1/p)`. -/
theorem exists_norm_eulerTail_le :
    ∃ C > 0, ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ {s : ℂ}, 1 / 2 ≤ s.re →
      ∀ {L : ℝ}, 0 ≤ L →
        ‖eulerTail S L s‖ ≤
          C * (6 : ℝ) ^ (-L) *
            Real.exp (6 * ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 18 * ∑ p ∈ S, (1 : ℝ) / p) := by
  let C₀ : ℝ := (7 : ℝ) ^ 145 * Real.exp (6 * 145 + 216 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)))
  refine ⟨(6 / 5) * C₀, by positivity, fun S hS s hs L hL ↦ ?_⟩
  let c : ℕ → ℂ := fun ℓ ↦
    ∑ A ∈ S.powersetCard ℓ, (-1 : ℂ) ^ A.card * ∏ p ∈ A, (p : ℂ) ^ (-s)
  have hpoly : ∀ z : ℂ, ∏ p ∈ S, (1 - z * (p : ℂ) ^ (-s)) =
      ∑ ℓ ∈ Finset.range (S.card + 1), c ℓ * z ^ ℓ := by
    intro z
    rw [prod_one_sub_z_cpow, ← Finset.sum_fiberwise_of_maps_to
      (g := Finset.card) (t := Finset.range (S.card + 1))
      (fun A hA ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card
        (Finset.mem_powerset.1 hA))))]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hpow : S.powerset.filter (fun A ↦ A.card = ℓ) = S.powersetCard ℓ := by
      ext A; simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [(Finset.mem_powersetCard.1 hA).2]
  let B : ℝ := C₀ * Real.exp (6 * ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 18 * ∑ p ∈ S, (1 : ℝ) / p)
  have hB : 0 ≤ B := by positivity
  have hcircle : ∀ θ : ℝ,
      ‖∑ ℓ ∈ Finset.range (S.card + 1),
          c ℓ * ((6 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ ℓ‖ ≤ B := by
    intro θ
    rw [← hpoly]
    have hz : ‖(6 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 6 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
    exact norm_prod_one_sub_circle_six_le hS hs hz
  have htail_eq : eulerTail S L s =
      ∑ ℓ ∈ (Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ)), c ℓ := by
    rw [eulerTail_def, ← Finset.sum_fiberwise_of_maps_to
      (g := Finset.card)
      (t := (Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ)))
      (fun A hA ↦ by
        rcases Finset.mem_filter.1 hA with ⟨hAS, hLA⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2
          (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hAS))), hLA⟩)]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hLℓ := (Finset.mem_filter.1 hℓ).2
    have hfilt : (S.powerset.filter (fun A ↦ L < (A.card : ℝ))).filter (fun A ↦ A.card = ℓ) =
        S.powersetCard ℓ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hAS, _⟩, rfl⟩; exact ⟨hAS, rfl⟩
      · rintro ⟨hAS, rfl⟩; exact ⟨⟨hAS, hLℓ⟩, rfl⟩
    rw [hfilt]
  rw [htail_eq]
  have hgeom_sum : ∑ ℓ ∈ (Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ)),
      ((6 : ℝ)⁻¹) ^ ℓ ≤ (6 / 5) * (6 : ℝ) ^ (-L) := by
    let m := ⌊L⌋₊ + 1
    have hsub : ∀ ℓ ∈ (Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ)), m ≤ ℓ := by
      intro ℓ hℓ
      exact Nat.succ_le_of_lt ((Nat.floor_lt hL).2 (Finset.mem_filter.1 hℓ).2)
    let T_set := ((Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ))).image (· - m)
    have himg : ∑ ℓ ∈ (Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ)),
          ((6 : ℝ)⁻¹) ^ ℓ = ((6 : ℝ)⁻¹) ^ m * ∑ k ∈ T_set, ((6 : ℝ)⁻¹) ^ k := by
      rw [Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [← pow_add, Nat.add_sub_of_le (hsub ℓ hℓ)]
      · intro ℓ₁ h₁ ℓ₂ h₂ heq
        dsimp only at heq
        have := hsub ℓ₁ h₁; have := hsub ℓ₂ h₂; omega
    rw [himg]
    have htsum : ∑ k ∈ T_set, ((6 : ℝ)⁻¹) ^ k ≤ (1 - (6 : ℝ)⁻¹)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).sum_le_tsum T_set
        fun _ _ ↦ by positivity
    have hpow_le : ((6 : ℝ)⁻¹) ^ m ≤ (6 : ℝ) ^ (-L) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : L < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one L
      linarith
    calc ((6 : ℝ)⁻¹) ^ m * ∑ k ∈ T_set, ((6 : ℝ)⁻¹) ^ k
        ≤ (6 : ℝ) ^ (-L) * (1 - (6 : ℝ)⁻¹)⁻¹ :=
          mul_le_mul hpow_le htsum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (6 / 5) * (6 : ℝ) ^ (-L) := by norm_num; ring
  calc ‖∑ ℓ ∈ (Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ)), c ℓ‖
      ≤ ∑ ℓ ∈ (Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ)), ‖c ℓ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ℓ ∈ (Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ)),
          B * ((6 : ℝ)⁻¹) ^ ℓ :=
        Finset.sum_le_sum fun ℓ hℓ ↦
          poly_coeff_le_of_circle_bound (by norm_num) hcircle (Finset.mem_filter.1 hℓ).1
    _ = B * ∑ ℓ ∈ (Finset.range (S.card + 1)).filter (fun ℓ : ℕ ↦ L < (ℓ : ℝ)),
          ((6 : ℝ)⁻¹) ^ ℓ := by
        rw [← Finset.mul_sum]
    _ ≤ B * ((6 / 5) * (6 : ℝ) ^ (-L)) := mul_le_mul_of_nonneg_left hgeom_sum hB
    _ = (6 / 5) * C₀ * (6 : ℝ) ^ (-L) *
          Real.exp (6 * ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 18 * ∑ p ∈ S, (1 : ℝ) / p) := by
        dsimp [B]; ring

/-! ### Part 3: Pointwise Mollifier Approximation (Complex-Sum and Lemma 4 Forms) -/

private lemma rpow_neg_half_le_three_fourths {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (p : ℝ) ^ (-σ) ≤ 3 / 4 := by
  have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_le_rpow_of_exponent_le (mod_cast hp.one_le) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos two_pos (mod_cast hp.two_le) (by norm_num))
  have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]

private lemma prod_one_sub_eq_exp_sum_log {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ∏ p ∈ S, (1 - (p : ℂ) ^ (-s)) = Complex.exp (∑ p ∈ S, Complex.log (1 - (p : ℂ) ^ (-s))) := by
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun p hp ↦ (Complex.exp_log ?_).symm
  intro h0
  have hnorm1 : ‖(p : ℂ) ^ (-s)‖ = 1 := by
    have : (p : ℂ) ^ (-s) = 1 := by linear_combination -h0
    rw [this, norm_one]
  rw [Complex.norm_natCast_cpow_of_pos (hS p hp).pos, Complex.neg_re] at hnorm1
  linarith [rpow_neg_half_le_three_fourths (hS p hp) hs]

private lemma logTaylor_neg_eq_neg_sum (m : ℕ) (z : ℂ) :
    Complex.logTaylor (m + 1) (-z) = -(∑ k ∈ Finset.Icc 1 m, z ^ k / (k : ℂ)) := by
  induction m with
  | zero => simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
  | succ m ih =>
    rw [Complex.logTaylor_succ, Pi.add_apply, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), neg_add, add_comm]
    congr 1
    have hsign : (-1 : ℂ) ^ (m + 2) * (-z) ^ (m + 1) = -(z ^ (m + 1)) := by
      rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, ← pow_add,
        show (m + 2) + (m + 1) = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul]
      ring
    rw [hsign, neg_div]

private lemma norm_neg_log_one_sub_sub_sum_le {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) {m : ℕ} (hm : 1 ≤ m) :
    ‖-Complex.log (1 - z) - ∑ k ∈ Finset.Icc 1 m, z ^ k / (k : ℂ)‖ ≤ 2 * ‖z‖ ^ (m + 1) := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have h := Complex.norm_log_one_sub_inv_add_logTaylor_neg_le m hz1
  have hinv : Complex.log (1 - z)⁻¹ = -Complex.log (1 - z) :=
    Complex.log_inv _ (Complex.slitPlane_arg_ne_pi
      (by simpa [sub_eq_add_neg] using
        Complex.mem_slitPlane_of_norm_lt_one (norm_neg z ▸ hz1)))
  rw [hinv, logTaylor_neg_eq_neg_sum, ← sub_eq_add_neg] at h
  have h4 : (1 - ‖z‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
  calc ‖-Complex.log (1 - z) - ∑ k ∈ Finset.Icc 1 m, z ^ k / (k : ℂ)‖
      ≤ ‖z‖ ^ (m + 1) * (1 - ‖z‖)⁻¹ / ((m : ℝ) + 1) := h
    _ ≤ ‖z‖ ^ (m + 1) * 4 / 2 := by gcongr
    _ = 2 * ‖z‖ ^ (m + 1) := by ring

private lemma norm_prod_one_sub_sub_eulerTail_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) {M E : ℂ} (hME : M + E = ∏ p ∈ S, (1 - (p : ℂ) ^ (-s)))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hE : ‖E‖ ≤ δ * ‖∏ p ∈ S, (1 - (p : ℂ) ^ (-s))‖) :
    M ≠ 0 ∧ |Real.log ‖M⁻¹‖ - (∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s))).re)| ≤ 2 * δ := by
  set P : ℂ := ∏ p ∈ S, (1 - (p : ℂ) ^ (-s))
  have hP_eq : P = Complex.exp (∑ p ∈ S, Complex.log (1 - (p : ℂ) ^ (-s))) :=
    prod_one_sub_eq_exp_sum_log hS hs
  have hP_pos : 0 < ‖P‖ := by rw [hP_eq, Complex.norm_exp]; exact Real.exp_pos _
  have hM_eq : M = P - E := by linear_combination hME
  have hM_lower : (1 - δ) * ‖P‖ ≤ ‖M‖ := by
    calc (1 - δ) * ‖P‖ = ‖P‖ - δ * ‖P‖ := by ring
      _ ≤ ‖P‖ - ‖E‖ := by linarith
      _ ≤ ‖P - E‖ := norm_sub_norm_le P E
      _ = ‖M‖ := by rw [← hM_eq]
  have hM_upper : ‖M‖ ≤ (1 + δ) * ‖P‖ := by
    calc ‖M‖ = ‖P - E‖ := by rw [hM_eq]
      _ ≤ ‖P‖ + ‖E‖ := norm_sub_le P E
      _ ≤ ‖P‖ + δ * ‖P‖ := by linarith
      _ = (1 + δ) * ‖P‖ := by ring
  have hM_pos : 0 < ‖M‖ := lt_of_lt_of_le (mul_pos (by linarith) hP_pos) hM_lower
  have hM_ne : M ≠ 0 := norm_ne_zero_iff.1 hM_pos.ne'
  have hlogP : Real.log ‖P‖ = ∑ p ∈ S, (Complex.log (1 - (p : ℂ) ^ (-s))).re := by
    rw [hP_eq, Complex.norm_exp, Real.log_exp, Complex.re_sum]
  have hlog_inv : Real.log ‖M⁻¹‖ - (∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s))).re) =
      -(Real.log (‖M‖ / ‖P‖)) := by
    have hneg : (∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s))).re) = -Real.log ‖P‖ := by
      rw [hlogP, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Complex.neg_re _
    rw [norm_inv, Real.log_inv, hneg, Real.log_div hM_pos.ne' hP_pos.ne']; ring
  have hratio_pos : 0 < ‖M‖ / ‖P‖ := div_pos hM_pos hP_pos
  have hratio_lo : 1 - δ ≤ ‖M‖ / ‖P‖ := (le_div_iff₀ hP_pos).2 hM_lower
  have hratio_hi : ‖M‖ / ‖P‖ ≤ 1 + δ := (div_le_iff₀ hP_pos).2 hM_upper
  have hlog_upper : Real.log (‖M‖ / ‖P‖) ≤ δ :=
    (Real.log_le_sub_one_of_pos hratio_pos).trans (by linarith)
  have hlog_lower : -(2 * δ) ≤ Real.log (‖M‖ / ‖P‖) := by
    have hinv_le : (‖M‖ / ‖P‖)⁻¹ - 1 ≤ 2 * δ := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hratio_pos]; nlinarith
    have hlog_inv_le := Real.log_le_sub_one_of_pos (inv_pos.2 hratio_pos)
    rw [Real.log_inv] at hlog_inv_le; linarith
  refine ⟨hM_ne, ?_⟩
  rw [hlog_inv, abs_neg, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma norm_prime_cpow_sq_div_two_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖((p : ℂ) ^ (-s)) ^ 2 / 2‖ ≤ (1 / 2 : ℝ) * ((1 : ℝ) / p) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.pos
  rw [norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re,
    show (‖(2 : ℂ)‖ : ℝ) = 2 by simp, div_eq_mul_inv, mul_comm, ← one_div, pow_two,
    ← Real.rpow_add hp_pos]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc (p : ℝ) ^ (-s.re + -s.re)
      ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (mod_cast hp.one_le) (by linarith)
    _ = 1 / p := by rw [Real.rpow_neg_one, one_div]

private lemma exists_prod_one_sub_cpow_norm_ge :
    ∃ c > 0, ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ {s : ℂ}, 1 / 2 ≤ s.re →
      c * Real.exp (-(‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + (1 / 2) * ∑ p ∈ S, (1 : ℝ) / p)) ≤
        ‖∏ p ∈ S, (1 - (p : ℂ) ^ (-s))‖ := by
  let S_const : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  refine ⟨Real.exp (-(2 * S_const)), Real.exp_pos _, fun S hS s hs ↦ ?_⟩
  rw [prod_one_sub_eq_exp_sum_log hS hs, Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hneg_re : (∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s)))).re =
      -(∑ p ∈ S, Complex.log (1 - (p : ℂ) ^ (-s))).re := by
    rw [Finset.sum_neg_distrib, Complex.neg_re]
  suffices h : (∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s)))).re ≤
      ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + (1 / 2) * ∑ p ∈ S, (1 : ℝ) / p + 2 * S_const by linarith
  have hdecomp : ∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s))) =
      (∑ p ∈ S, (p : ℂ) ^ (-s)) + (∑ p ∈ S, ((p : ℂ) ^ (-s)) ^ 2 / 2) +
        ∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s)) -
          ((p : ℂ) ^ (-s) + ((p : ℂ) ^ (-s)) ^ 2 / 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdecomp, Complex.add_re, Complex.add_re]
  have h1 : (∑ p ∈ S, (p : ℂ) ^ (-s)).re ≤ ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ := Complex.re_le_norm _
  have h2 : (∑ p ∈ S, ((p : ℂ) ^ (-s)) ^ 2 / 2).re ≤ (1 / 2) * ∑ p ∈ S, (1 : ℝ) / p := by
    calc (∑ p ∈ S, ((p : ℂ) ^ (-s)) ^ 2 / 2).re
        ≤ ‖∑ p ∈ S, ((p : ℂ) ^ (-s)) ^ 2 / 2‖ := Complex.re_le_norm _
      _ ≤ ∑ p ∈ S, ‖((p : ℂ) ^ (-s)) ^ 2 / 2‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ S, (1 / 2 : ℝ) * ((1 : ℝ) / p) :=
          Finset.sum_le_sum fun p hp ↦ norm_prime_cpow_sq_div_two_le (hS p hp) hs
      _ = (1 / 2) * ∑ p ∈ S, (1 : ℝ) / p := by rw [← Finset.mul_sum]
  have h3 : (∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s)) -
        ((p : ℂ) ^ (-s) + ((p : ℂ) ^ (-s)) ^ 2 / 2))).re ≤ 2 * S_const := by
    calc (∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s)) -
            ((p : ℂ) ^ (-s) + ((p : ℂ) ^ (-s)) ^ 2 / 2))).re
        ≤ ‖∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-s)) -
            ((p : ℂ) ^ (-s) + ((p : ℂ) ^ (-s)) ^ 2 / 2))‖ := Complex.re_le_norm _
      _ ≤ ∑ p ∈ S, 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
          have hp_pos : (0 : ℝ) < p := mod_cast (hS p hp).pos
          have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
            rw [Complex.norm_natCast_cpow_of_pos (hS p hp).pos, Complex.neg_re]
          have hIcc2 : ∑ k ∈ Finset.Icc (1 : ℕ) 2, ((p : ℂ) ^ (-s)) ^ k / (k : ℂ) =
              (p : ℂ) ^ (-s) + ((p : ℂ) ^ (-s)) ^ 2 / 2 := by
            rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]; simp
          rw [← hIcc2]
          refine (norm_neg_log_one_sub_sub_sum_le
            (hnorm ▸ rpow_neg_half_le_three_fourths (hS p hp) hs) (by norm_num)).trans ?_
          rw [hnorm, ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 3, ← Real.rpow_mul hp_pos.le]
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (mod_cast (hS p hp).one_le)
              (by push_cast; linarith)) (by norm_num)
      _ = 2 * ∑ p ∈ S, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 2 * S_const := by
          gcongr
          exact (Real.summable_nat_rpow.2 (by norm_num)).sum_le_tsum S
            fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  linarith

private lemma log_six_gt_seven_fourths : (7 / 4 : ℝ) < Real.log 6 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have hexp : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow4 : (Real.exp (7 / 4 : ℝ)) ^ 4 = Real.exp 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : (Real.exp (7 / 4 : ℝ)) ^ 4 < (6 : ℝ) ^ 4 := by
    calc (Real.exp (7 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 7 := by rw [hpow4, hexp7]
      _ < (272 / 100 : ℝ) ^ 7 := pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by norm_num)
      _ < (6 : ℝ) ^ 4 := by norm_num
  by_contra hle; push Not at hle
  exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hle 4) hlt

private lemma eulerTail_ratio_le_of_sum_le {S : Finset ℕ} {s : ℂ}
    {C_tail c_prod u c_sum c_rec : ℝ}
    (hC : 0 < C_tail) (hc : 0 < c_prod) (hu1 : 1 ≤ u)
    (hsum : ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ ≤ c_sum * Real.log u)
    (hrec : ∑ p ∈ S, (1 : ℝ) / p ≤ c_rec * Real.log u)
    (htail : ‖eulerTail S (100 * Real.log u) s‖ ≤
      C_tail * (6 : ℝ) ^ (-(100 * Real.log u)) *
        Real.exp (6 * ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 18 * ∑ p ∈ S, (1 : ℝ) / p))
    (hprod : c_prod * Real.exp (-(‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + (1 / 2) * ∑ p ∈ S, (1 : ℝ) / p)) ≤
      ‖∏ p ∈ S, (1 - (p : ℂ) ^ (-s))‖)
    {γ : ℝ} (hγ : 7 * c_sum + (37 / 2 : ℝ) * c_rec + γ ≤ 175) :
    ‖eulerTail S (100 * Real.log u) s‖ ≤
      (C_tail / c_prod) * u ^ (-γ) * ‖∏ p ∈ S, (1 - (p : ℂ) ^ (-s))‖ := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
  have h6_exp : (6 : ℝ) ^ (-(100 * Real.log u)) ≤ u ^ (-(175 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6), Real.rpow_def_of_pos hu0, Real.exp_le_exp]
    have h74 : (175 : ℝ) / 100 ≤ Real.log 6 := by linarith [log_six_gt_seven_fourths]
    nlinarith
  let A : ℝ := ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + (1 / 2) * ∑ p ∈ S, (1 : ℝ) / p
  let B : ℝ := 6 * ‖∑ p ∈ S, (p : ℂ) ^ (-s)‖ + 18 * ∑ p ∈ S, (1 : ℝ) / p
  have hprod_inv : 1 ≤ c_prod⁻¹ * Real.exp A * ‖∏ p ∈ S, (1 - (p : ℂ) ^ (-s))‖ := by
    have hmul := mul_le_mul_of_nonneg_left hprod
      (mul_nonneg (inv_nonneg.2 hc.le) (Real.exp_pos A).le)
    have hlhs : c_prod⁻¹ * Real.exp A * (c_prod * Real.exp (-A)) = 1 := by
      calc c_prod⁻¹ * Real.exp A * (c_prod * Real.exp (-A))
          = (c_prod⁻¹ * c_prod) * (Real.exp A * Real.exp (-A)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hc.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            mul_one]
    linarith
  calc ‖eulerTail S (100 * Real.log u) s‖
      ≤ C_tail * (6 : ℝ) ^ (-(100 * Real.log u)) * Real.exp B := htail
    _ ≤ C_tail * u ^ (-(175 : ℝ)) * Real.exp B := by gcongr
    _ ≤ (C_tail * u ^ (-(175 : ℝ)) * Real.exp B) *
          (c_prod⁻¹ * Real.exp A * ‖∏ p ∈ S, (1 - (p : ℂ) ^ (-s))‖) :=
        le_mul_of_one_le_right (by positivity) hprod_inv
    _ = (C_tail / c_prod) * (u ^ (-(175 : ℝ)) * Real.exp (B + A)) *
          ‖∏ p ∈ S, (1 - (p : ℂ) ^ (-s))‖ := by
        rw [Real.exp_add B A, div_eq_mul_inv]; ring
    _ ≤ (C_tail / c_prod) * u ^ (-γ) * ‖∏ p ∈ S, (1 - (p : ℂ) ^ (-s))‖ := by
        gcongr
        rw [Real.rpow_def_of_pos hu0, Real.rpow_def_of_pos hu0, ← Real.exp_add, Real.exp_le_exp]
        dsimp only [A, B]
        nlinarith

private lemma complexPrimeSum_zero_eq (B : ℝ) (s : ℂ) :
    complexPrimeSum 0 B s = ∑ p ∈ (Finset.Iic ⌊B⌋₊).filter Nat.Prime, (p : ℂ) ^ (-s) := by
  rw [complexPrimeSum_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Iic, and_iff_left_iff_imp]
  intro h; exact Nat.cast_pos.2 h.2.pos

/-- Pointwise approximation of `log ‖(mollifier K' T s)⁻¹‖` by the Euler-product logarithm sum
`∑_{p ≤ X} Re(-log(1 - p^{-s}))` when the two complex prime sums are at most `9.5 log log T`
and `9.5 log log log T`. -/
theorem eventually_abs_log_norm_mollifier_inv_sub_sum_neg_log_le {K' : ℝ} (hK' : 0 < K') :
    ∃ C > 0, ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖complexPrimeSum 0 (paramY K' T) s‖ ≤ 9.5 * Real.log (Real.log T) →
      ‖complexPrimeSum (paramY K' T) (paramX K' T) s‖ ≤
        9.5 * Real.log (Real.log (Real.log T)) →
      mollifier K' T s ≠ 0 ∧
        |Real.log ‖(mollifier K' T s)⁻¹‖ -
          ∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
            (-Complex.log (1 - (p : ℂ) ^ (-s))).re| ≤
          C * (Real.log (Real.log T)) ^ (-(90 : ℝ)) := by
  obtain ⟨C_tail, hC_tail, htail_all⟩ := exists_norm_eulerTail_le
  obtain ⟨c_prod, hc_prod, hprod_all⟩ := exists_prod_one_sub_cpow_norm_ge
  refine ⟨4 * (C_tail / c_prod), by positivity, ?_⟩
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop := hlog.comp hlog
  have hdecay : Tendsto (fun u : ℝ ↦ (C_tail / c_prod) * u ^ (-(90 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 90)).const_mul (C_tail / c_prod)
  filter_upwards [eventually_two_le_paramY_le_paramX hK',
    eventually_sum_primes_inv_paramY_le hK',
    eventually_sum_primes_inv_paramY_paramX_le hK',
    hlog.eventually_ge_atTop 1, hll.eventually_ge_atTop 1,
    (hdecay.comp hll).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
    T ⟨h2Y, hYX⟩ hrecY hrecYX hlog1 hll1 hsmall s hs hsum1 hsum2
  set S₁ : Finset ℕ := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set S₂ : Finset ℕ := ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
    (fun p : ℕ ↦ paramY K' T < (p : ℝ))
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun _ hp ↦ (Finset.mem_filter.1 hp).2
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun _ hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
  have hll_le_log : Real.log (Real.log T) ≤ Real.log T := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hlog1)]
  have hpow_mono : (Real.log T) ^ (-(90 : ℝ)) ≤ (Real.log (Real.log T)) ^ (-(90 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hll1) hll_le_log (by norm_num)
  have hδ2_le : (C_tail / c_prod) * (Real.log (Real.log T)) ^ (-(90 : ℝ)) ≤ 1 / 4 := hsmall.le
  have hδ1_le : (C_tail / c_prod) * (Real.log T) ^ (-(90 : ℝ)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hpow_mono (by positivity)).trans hδ2_le
  have hE1 : ‖eulerTail S₁ (100 * Real.log (Real.log T)) s‖ ≤
      ((C_tail / c_prod) * (Real.log T) ^ (-(90 : ℝ))) *
        ‖∏ p ∈ S₁, (1 - (p : ℂ) ^ (-s))‖ :=
    eulerTail_ratio_le_of_sum_le (c_rec := 1) hC_tail hc_prod hlog1
      (by simpa [S₁, complexPrimeSum_zero_eq] using hsum1)
      (by simpa [S₁] using hrecY)
      (htail_all S₁ hS₁ hs (by linarith : 0 ≤ 100 * Real.log (Real.log T)))
      (hprod_all S₁ hS₁ hs) (by norm_num)
  have hE2 : ‖eulerTail S₂ (100 * Real.log (Real.log (Real.log T))) s‖ ≤
      ((C_tail / c_prod) * (Real.log (Real.log T)) ^ (-(90 : ℝ))) *
        ‖∏ p ∈ S₂, (1 - (p : ℂ) ^ (-s))‖ :=
    eulerTail_ratio_le_of_sum_le (c_rec := 1) hC_tail hc_prod hll1
      (by simpa [S₂, complexPrimeSum_def] using hsum2)
      (by simpa [S₂] using hrecYX)
      (htail_all S₂ hS₂ hs (mul_nonneg (by norm_num) (Real.log_nonneg hll1)))
      (hprod_all S₂ hS₂ hs) (by norm_num)
  obtain ⟨hM1_ne, hM1_bd⟩ := norm_prod_one_sub_sub_eulerTail_ge hS₁ hs
    (mollifier1_add_eulerTail K' T s) (by positivity) hδ1_le hE1
  obtain ⟨hM2_ne, hM2_bd⟩ := norm_prod_one_sub_sub_eulerTail_ge hS₂ hs
    (mollifier2_add_eulerTail K' T s) (by positivity) hδ2_le hE2
  have h0Y : 0 ≤ paramY K' T := by linarith
  have hM_mul : mollifier K' T s = mollifier1 K' T s * mollifier2 K' T s :=
    mollifier_eq_mul h0Y s
  refine ⟨by rw [hM_mul]; exact mul_ne_zero hM1_ne hM2_ne, ?_⟩
  have hlogM : Real.log ‖(mollifier K' T s)⁻¹‖ =
      Real.log ‖(mollifier1 K' T s)⁻¹‖ + Real.log ‖(mollifier2 K' T s)⁻¹‖ := by
    rw [hM_mul, mul_inv, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 (inv_ne_zero hM1_ne))
        (norm_ne_zero_iff.2 (inv_ne_zero hM2_ne))]
  obtain ⟨hunion, hdisj⟩ := primes_Iic_eq_union h0Y hYX
  have hsumX : (∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
      (-Complex.log (1 - (p : ℂ) ^ (-s))).re) =
      (∑ p ∈ S₁, (-Complex.log (1 - (p : ℂ) ^ (-s))).re) +
        ∑ p ∈ S₂, (-Complex.log (1 - (p : ℂ) ^ (-s))).re := by
    rw [hunion, Finset.sum_union hdisj]
  rw [hlogM, hsumX, show Real.log ‖(mollifier1 K' T s)⁻¹‖ + Real.log ‖(mollifier2 K' T s)⁻¹‖ -
      ((∑ p ∈ S₁, (-Complex.log (1 - (p : ℂ) ^ (-s))).re) +
        ∑ p ∈ S₂, (-Complex.log (1 - (p : ℂ) ^ (-s))).re) =
      (Real.log ‖(mollifier1 K' T s)⁻¹‖ - ∑ p ∈ S₁, (-Complex.log (1 - (p : ℂ) ^ (-s))).re) +
      (Real.log ‖(mollifier2 K' T s)⁻¹‖ - ∑ p ∈ S₂, (-Complex.log (1 - (p : ℂ) ^ (-s))).re)
    by ring]
  have h1' : |Real.log ‖(mollifier1 K' T s)⁻¹‖ -
        ∑ p ∈ S₁, (-Complex.log (1 - (p : ℂ) ^ (-s))).re| ≤
      2 * ((C_tail / c_prod) * (Real.log (Real.log T)) ^ (-(90 : ℝ))) :=
    hM1_bd.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow_mono (by positivity)) (by norm_num))
  calc |(_ + _)| ≤ |_ - _| + |_ - _| := abs_add_le _ _
    _ ≤ 2 * ((C_tail / c_prod) * (Real.log (Real.log T)) ^ (-(90 : ℝ))) +
          2 * ((C_tail / c_prod) * (Real.log (Real.log T)) ^ (-(90 : ℝ))) := add_le_add h1' hM2_bd
    _ = 4 * (C_tail / c_prod) * (Real.log (Real.log T)) ^ (-(90 : ℝ)) := by ring

private lemma natCast_pow_cpow (p k : ℕ) (z : ℂ) :
    ((p ^ k : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, pow_succ, ← ih]
    simpa [Nat.cast_pow] using Complex.mul_cpow_ofReal_nonneg
      (Nat.cast_nonneg (α := ℝ) (p ^ k)) (Nat.cast_nonneg (α := ℝ) p) z

private lemma primesLE_eq_filter_Iic (N : ℕ) :
    Nat.primesLE N = (Finset.Iic N).filter Nat.Prime := by
  ext p; simp [Nat.mem_primesLE]

private lemma primePowerSum_eq_sum_primesLE (X : ℝ) (s : ℂ) :
    primePowerSum X s =
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊X⌋₊),
        ((p : ℂ) ^ (-s)) ^ k / (k : ℂ) := by
  let g : ℕ → ℂ := fun n ↦
    ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  have hg_zero : ∀ n, ¬IsPrimePow n → g n = 0 := fun n hn ↦ by
    simp [g, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn]
  have hIcc : primePowerSum X s = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, g n := by
    rw [primePowerSum_def]
    by_cases h0 : ⌊X⌋₊ = 0
    · simp [h0]
    · have h1 : Finset.Icc 1 ⌊X⌋₊ = insert 1 (Finset.Icc 2 ⌊X⌋₊) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]; simp [g]
  rw [hIcc, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log hg_zero]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (mod_cast hprime.one_lt)).ne'
  have hcoef : ArithmeticFunction.vonMangoldt (p ^ k) / Real.log ((p ^ k : ℕ) : ℝ) =
      (k : ℝ)⁻¹ := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
      ArithmeticFunction.vonMangoldt_apply_prime hprime, Nat.cast_pow, Real.log_pow]
    field_simp [hlogp, Nat.cast_ne_zero.2 hk0]
  dsimp only [g]
  rw [hcoef, natCast_pow_cpow, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

private lemma norm_sum_neg_log_sub_primePowerSum_le {X : ℝ} (hX : 2 ≤ X)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖(∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, (-Complex.log (1 - (p : ℂ) ^ (-s)))) -
        primePowerSum X s‖ ≤
      2 * X ^ (-(s.re - 1 / 2)) * ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
  rw [primePowerSum_eq_sum_primesLE, primesLE_eq_filter_Iic, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases Finset.mem_filter.1 hp with ⟨hp_le, hprime⟩
  have hm : 1 ≤ Nat.log p ⌊X⌋₊ := Nat.log_pos hprime.one_lt (Finset.mem_Iic.1 hp_le)
  have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
  refine (norm_neg_log_one_sub_sub_sum_le
    (hnorm ▸ rpow_neg_half_le_three_fourths hprime hs) hm).trans ?_
  rw [hnorm]
  set m : ℕ := Nat.log p ⌊X⌋₊
  have hp_pos : (0 : ℝ) < p := mod_cast hprime.pos
  have hpow_gt : X ≤ (p : ℝ) ^ (m + 1) := by
    have hnat : ⌊X⌋₊ + 1 ≤ p ^ (m + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hprime.one_lt _)
    have hreal : (⌊X⌋₊ : ℝ) + 1 ≤ (p : ℝ) ^ (m + 1) := by exact_mod_cast hnat
    linarith [Nat.lt_floor_add_one X]
  have hsplit_pow : ((p : ℝ) ^ (-s.re)) ^ (m + 1) =
      ((p : ℝ) ^ (m + 1)) ^ (-(1 / 2 : ℝ)) * ((p : ℝ) ^ (m + 1)) ^ (-(s.re - 1 / 2)) := by
    rw [← Real.rpow_add (pow_pos hp_pos _), ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) (m + 1),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast (p : ℝ) (m + 1), ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have h1 : ((p : ℝ) ^ (m + 1)) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) / p := by
    rw [← Real.rpow_natCast (p : ℝ) (m + 1), ← Real.rpow_mul hp_pos.le]
    have hexp : ((m + 1 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) ≤ -1 := by
      have : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
      linarith
    calc (p : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (-(1 / 2 : ℝ)))
        ≤ (p : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (mod_cast hprime.one_le) hexp
      _ = 1 / p := by rw [Real.rpow_neg_one, one_div]
  have h2 : ((p : ℝ) ^ (m + 1)) ^ (-(s.re - 1 / 2)) ≤ X ^ (-(s.re - 1 / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hpow_gt (by linarith)
  rw [hsplit_pow]
  have hmul := mul_le_mul h1 h2 (Real.rpow_nonneg (pow_nonneg hp_pos.le _) _) (by positivity)
  linarith

/-- Pointwise approximation of `log ‖(mollifier K' T s)⁻¹‖` by `Re 𝒫_X(s)` along `Re s = σ₀`
when `K' > 0`, `85 * K' ≤ K`, and the two complex prime sums are at most `9.5 log log T` and
`9.5 log log log T`. -/
theorem eventually_mollifier_approx_sigmaZero {K K' : ℝ} (hK' : 0 < K') (hK : 85 * K' ≤ K) :
    ∃ C > 0, ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, s.re = sigmaZero K T →
      ‖complexPrimeSum 0 (paramY K' T) s‖ ≤ 9.5 * Real.log (Real.log T) →
      ‖complexPrimeSum (paramY K' T) (paramX K' T) s‖ ≤
        9.5 * Real.log (Real.log (Real.log T)) →
      mollifier K' T s ≠ 0 ∧
        |Real.log ‖(mollifier K' T s)⁻¹‖ - (primePowerSum (paramX K' T) s).re| ≤
          C * (Real.log (Real.log T)) ^ (-80 : ℝ) := by
  obtain ⟨C₁, hC₁, happrox⟩ := eventually_abs_log_norm_mollifier_inv_sub_sum_neg_log_le hK'
  refine ⟨C₁ + 4, by positivity, ?_⟩
  have hKpos : 0 < K := by linarith
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop := hlog.comp hlog
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_sigmaZero_mem hKpos,
    eventually_two_le_paramY_le_paramX hK', eventually_log_log_log_pos,
    hll.eventually_ge_atTop 1, eventually_sum_primes_inv_paramY_le hK',
    eventually_sum_primes_inv_paramY_paramX_le hK', happrox] with
    T hT1 ⟨hσlo, _⟩ ⟨h2Y, hYX⟩ hlll hll1 hrecY hrecYX hstep s hs hsum1 hsum2
  have hs_half : 1 / 2 ≤ s.re := by linarith
  obtain ⟨hM_ne, hM_bd⟩ := hstep s hs_half hsum1 hsum2
  refine ⟨hM_ne, ?_⟩
  have hTpos : 0 < T := zero_lt_one.trans hT1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT1
  have hll_pos : 0 < Real.log (Real.log T) := lt_of_lt_of_le zero_lt_one hll1
  have hXpos : 0 < paramX K' T := by linarith
  have hXpow : (paramX K' T) ^ (-(sigmaZero K T - 1 / 2)) =
      (Real.log (Real.log T)) ^ (-(K / K')) := by
    rw [Real.rpow_def_of_pos hXpos, Real.rpow_def_of_pos hll_pos, log_paramX hTpos, sigmaZero_def,
      paramW_def, add_sub_cancel_left]
    congr 1; field_simp [hK'.ne', hlogT_pos.ne', hlll.ne']
  have hrecX : ∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
      2 * Real.log (Real.log T) := by
    obtain ⟨hunion, hdisj⟩ := primes_Iic_eq_union (by linarith : 0 ≤ paramY K' T) hYX
    rw [hunion, Finset.sum_union hdisj]
    have hlll_le : Real.log (Real.log (Real.log T)) ≤ Real.log (Real.log T) := by
      linarith [Real.log_le_sub_one_of_pos hll_pos]
    linarith
  have hre_diff : |(∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
      (-Complex.log (1 - (p : ℂ) ^ (-s))).re) - (primePowerSum (paramX K' T) s).re| ≤
      4 * (Real.log (Real.log T)) ^ (-80 : ℝ) := by
    have hre_eq : (∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
        (-Complex.log (1 - (p : ℂ) ^ (-s))).re) - (primePowerSum (paramX K' T) s).re =
        ((∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
          (-Complex.log (1 - (p : ℂ) ^ (-s)))) - primePowerSum (paramX K' T) s).re := by
      rw [Complex.sub_re, Complex.re_sum]
    rw [hre_eq]
    calc |((∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
            (-Complex.log (1 - (p : ℂ) ^ (-s)))) - primePowerSum (paramX K' T) s).re|
        ≤ ‖(∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
            (-Complex.log (1 - (p : ℂ) ^ (-s)))) - primePowerSum (paramX K' T) s‖ :=
          Complex.abs_re_le_norm _
      _ ≤ 2 * (paramX K' T) ^ (-(s.re - 1 / 2)) *
            ∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p :=
          norm_sum_neg_log_sub_primePowerSum_le (by linarith) hs_half
      _ ≤ 2 * (Real.log (Real.log T)) ^ (-(K / K')) * (2 * Real.log (Real.log T)) := by
          rw [hs, hXpow]; exact mul_le_mul_of_nonneg_left hrecX (by positivity)
      _ = 4 * (Real.log (Real.log T)) ^ (-(K / K') + 1) := by
          rw [Real.rpow_add_one hll_pos.ne']; ring
      _ ≤ 4 * (Real.log (Real.log T)) ^ (-80 : ℝ) := by
          gcongr
          have h85 : (85 : ℝ) ≤ K / K' := (le_div_iff₀ hK').2 hK
          linarith
  have h90_le_80 : (Real.log (Real.log T)) ^ (-(90 : ℝ)) ≤
      (Real.log (Real.log T)) ^ (-80 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hll1 (by norm_num)
  have htri := abs_sub_le (Real.log ‖(mollifier K' T s)⁻¹‖)
    (∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime, (-Complex.log (1 - (p : ℂ) ^ (-s))).re)
    (primePowerSum (paramX K' T) s).re
  have hM_bd' : |Real.log ‖(mollifier K' T s)⁻¹‖ -
      ∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
        (-Complex.log (1 - (p : ℂ) ^ (-s))).re| ≤
      C₁ * (Real.log (Real.log T)) ^ (-80 : ℝ) :=
    hM_bd.trans (mul_le_mul_of_nonneg_left h90_le_80 hC₁.le)
  linarith

private lemma primePowerSum_split {X : ℝ} (hX : 0 ≤ X) (s : ℂ) :
    primePowerSum X s =
      complexPrimeSum 0 X s +
        (∑ p ∈ (Finset.Iic ⌊Real.sqrt X⌋₊).filter Nat.Prime, ((p : ℂ) ^ (-s)) ^ 2 / 2) +
        ∑ p ∈ Nat.primesLE ⌊X⌋₊, ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊),
          ((p : ℂ) ^ (-s)) ^ k / (k : ℂ) := by
  rw [primePowerSum_eq_sum_primesLE, complexPrimeSum_zero_eq, ← primesLE_eq_filter_Iic]
  have hinner : ∀ p ∈ Nat.primesLE ⌊X⌋₊,
      (∑ k ∈ Finset.Icc 1 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)) =
        (p : ℂ) ^ (-s) +
          (if 2 ≤ Nat.log p ⌊X⌋₊ then ((p : ℂ) ^ (-s)) ^ 2 / 2 else 0) +
          ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ) := by
    intro p hp
    have hlog1 : 1 ≤ Nat.log p ⌊X⌋₊ :=
      Nat.log_pos (Nat.one_lt_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp)
    have h1 : Finset.Icc 1 (Nat.log p ⌊X⌋₊) = insert 1 (Finset.Icc 2 (Nat.log p ⌊X⌋₊)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), pow_one, Nat.cast_one, div_one]
    split_ifs with h2
    · have h2' : Finset.Icc 2 (Nat.log p ⌊X⌋₊) = insert 2 (Finset.Icc 3 (Nat.log p ⌊X⌋₊)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h2', Finset.sum_insert (by simp), Nat.cast_ofNat, add_assoc]
    · simp [Finset.Icc_eq_empty (by omega : ¬2 ≤ Nat.log p ⌊X⌋₊),
        Finset.Icc_eq_empty (by omega : ¬3 ≤ Nat.log p ⌊X⌋₊)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter]
  have hfilt : (Nat.primesLE ⌊X⌋₊).filter (fun p ↦ 2 ≤ Nat.log p ⌊X⌋₊) =
      (Finset.Iic ⌊Real.sqrt X⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Iic]
    constructor
    · rintro ⟨⟨_, hprime⟩, hlog2⟩
      have hsq : p ^ 2 ≤ ⌊X⌋₊ := Nat.pow_le_of_le_log (by have := hprime.pos; omega) hlog2
      have hsqR : (p : ℝ) ^ 2 ≤ X :=
        (by exact_mod_cast hsq : (p : ℝ) ^ 2 ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX)
      exact ⟨(Nat.le_floor_iff (Real.sqrt_nonneg X)).2 (Real.le_sqrt_of_sq_le hsqR), hprime⟩
    · rintro ⟨hp_sq, hprime⟩
      have hp_real : (p : ℝ) ≤ Real.sqrt X := (Nat.le_floor_iff (Real.sqrt_nonneg X)).1 hp_sq
      have hsqR : (p : ℝ) ^ 2 ≤ X :=
        (pow_le_pow_left₀ (Nat.cast_nonneg p) hp_real 2).trans_eq (Real.sq_sqrt hX)
      have hsqN : p ^ 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hsqR)
      exact ⟨⟨(Nat.le_self_pow (by norm_num) p).trans hsqN, hprime⟩,
        Nat.le_log_of_pow_le hprime.one_lt hsqN⟩
  rw [hfilt]

private lemma norm_higher_primePowerSum_le (X : ℝ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖∑ p ∈ Nat.primesLE ⌊X⌋₊, ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊),
        ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)‖ ≤
      (4 / 3 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ Nat.primesLE ⌊X⌋₊,
        ‖∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)‖
      ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (4 / 3 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hprime := Nat.prime_of_mem_primesLE hp
        have hp_pos : (0 : ℝ) < p := mod_cast hprime.pos
        set r : ℝ := (p : ℝ) ^ (-s.re)
        have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
        have hr34 : r ≤ 3 / 4 := rpow_neg_half_le_three_fourths hprime hs
        have hnorm : ‖(p : ℂ) ^ (-s)‖ = r := by
          rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
        have h1 : ‖∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)‖ ≤
            (1 / 3 : ℝ) * ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), r ^ k := by
          rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [norm_div, norm_pow, hnorm, Complex.norm_natCast, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (pow_nonneg hr_nn k) (by norm_num)
            (by exact_mod_cast (Finset.mem_Icc.1 hk).1)
        have hgeom : ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), r ^ k ≤ 4 * r ^ 3 := by
          let Tset := (Finset.Icc 3 (Nat.log p ⌊X⌋₊)).image (· - 3)
          have himg : ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), r ^ k = r ^ 3 * ∑ j ∈ Tset, r ^ j := by
            rw [Finset.mul_sum, Finset.sum_image]
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.1 hk).1]
            · intro a ha b hb hab
              dsimp only at hab
              have := (Finset.mem_Icc.1 ha).1; have := (Finset.mem_Icc.1 hb).1; omega
          have htsum : ∑ j ∈ Tset, r ^ j ≤ (1 - r)⁻¹ := by
            rw [← tsum_geometric_of_lt_one hr_nn (lt_of_le_of_lt hr34 (by norm_num))]
            exact (summable_geometric_of_lt_one hr_nn
              (lt_of_le_of_lt hr34 (by norm_num))).sum_le_tsum Tset fun _ _ ↦ pow_nonneg hr_nn _
          have h4 : (1 - r)⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          calc ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), r ^ k
              = r ^ 3 * ∑ j ∈ Tset, r ^ j := himg
            _ ≤ r ^ 3 * 4 := mul_le_mul_of_nonneg_left (htsum.trans h4) (pow_nonneg hr_nn 3)
            _ = 4 * r ^ 3 := by ring
        have hr3 : r ^ 3 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hp_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le (mod_cast hprime.one_le) (by linarith)
        nlinarith
    _ = (4 / 3 : ℝ) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ (4 / 3 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        gcongr
        exact (Real.summable_nat_rpow.2 (by norm_num)).sum_le_tsum _
          fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma eventually_sum_primes_inv_sqrt_diff_le {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop,
      (∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramX K' T)⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
        (∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime, (1 : ℝ) / p) ≤
        Real.log (Real.log (Real.log T)) := by
  set B := TauCeti.LFunctions.mertensConstant ℚ
  have hmX := (tendsto_sum_primes_inv_sub_log_log.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_paramX_atTop hK'))).eventually
    (gt_mem_nhds (show B < B + 1 / 2 by linarith))
  have hmY := (tendsto_sum_primes_inv_sub_log_log.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_paramY_atTop hK'))).eventually
    (lt_mem_nhds (show B - 1 / 2 < B by linarith))
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hllll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log (Real.log T)))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hll)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_log_log_log_pos,
    hll.eventually_gt_atTop 1, hllll.eventually_gt_atTop 1,
    eventually_two_le_paramY_le_paramX hK', hmX, hmY] with
    T hT1 hlll hll1 hllll1 ⟨h2Y, hYX⟩ hX hY
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hll0 : 0 < Real.log (Real.log T) := zero_lt_one.trans hll1
  have hlogX_pos : 0 < Real.log (paramX K' T) := Real.log_pos (by linarith)
  have hlogY_pos : 0 < Real.log (paramY K' T) := Real.log_pos (by linarith)
  have hdiff : Real.log (Real.log (Real.sqrt (paramX K' T))) -
      Real.log (Real.log (Real.sqrt (paramY K' T))) =
      Real.log (Real.log (Real.log T)) - Real.log (Real.log (Real.log (Real.log T))) := by
    rw [Real.log_sqrt (by linarith), Real.log_sqrt (by linarith),
      Real.log_div hlogX_pos.ne' two_ne_zero, Real.log_div hlogY_pos.ne' two_ne_zero,
      log_paramX hT0, log_paramY hT0,
      Real.log_div hlogT.ne' (mul_pos hK' hlll).ne',
      Real.log_div hlogT.ne' (mul_pos hK' hll0).ne',
      Real.log_mul hK'.ne' hlll.ne', Real.log_mul hK'.ne' hll0.ne']
    ring
  dsimp only [Function.comp_apply] at hX hY
  linarith

/-- **Lemma 4:** For `K' > 0` and `85 * K' ≤ K`, there exist `C > 0`
and `T₀` such that for all `T ≥ T₀` and `s : ℂ` with `s.re = sigmaZero K T`, whenever
`‖𝒫₁(s)‖ ≤ log log T`, `‖𝒫₂(s)‖ ≤ log log log T`, `|P₁(s)| ≤ log log T`, and
`|P₂(s)| ≤ log log log T`, we have
`|log ‖(M(s))⁻¹‖ - Re 𝒫_X(s)| ≤ C * (log log T) ^ (-80)`. -/
theorem exists_abs_log_norm_mollifier_inv_sub_primePowerSum_le {K K' : ℝ}
    (hK' : 0 < K') (hK : 85 * K' ≤ K) :
    ∃ C > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ s : ℂ, s.re = sigmaZero K T →
      ‖primePowerSum1 K' T s‖ ≤ Real.log (Real.log T) →
      ‖primePowerSum2 K' T s‖ ≤ Real.log (Real.log (Real.log T)) →
      |primeSum1 K' T s| ≤ Real.log (Real.log T) →
      |primeSum2 K' T s| ≤ Real.log (Real.log (Real.log T)) →
      |Real.log ‖(mollifier K' T s)⁻¹‖ - (primePowerSum (paramX K' T) s).re| ≤
        C * (Real.log (Real.log T)) ^ (-80 : ℝ) := by
  obtain ⟨C, hC, happrox⟩ := eventually_mollifier_approx_sigmaZero hK' hK
  refine ⟨C, hC, ?_⟩
  rw [← Filter.eventually_atTop]
  let C₃ : ℝ := (4 / 3 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hC₃_nn : 0 ≤ C₃ :=
    mul_nonneg (by norm_num) (tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hKpos : 0 < K := by linarith
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  filter_upwards [happrox, eventually_sigmaZero_mem hKpos,
    eventually_two_le_paramY_le_paramX hK', eventually_sum_primes_inv_paramY_le hK',
    eventually_sum_primes_inv_sqrt_diff_le hK', hll.eventually_ge_atTop (2 * C₃),
    hlll.eventually_ge_atTop (4 * C₃)] with
    T hstep ⟨hσlo, _⟩ ⟨h2Y, hYX⟩ hrecY hrec_sq hllC hlllC s hs hPP1 hPP2 _ _
  have hs_half : 1 / 2 ≤ s.re := by linarith
  have h0Y : 0 ≤ paramY K' T := by linarith
  have h0X : 0 ≤ paramX K' T := by linarith
  have hsum1_bd : ‖complexPrimeSum 0 (paramY K' T) s‖ ≤ 9.5 * Real.log (Real.log T) := by
    have hsp := primePowerSum_split h0Y s
    have hsub : complexPrimeSum 0 (paramY K' T) s = primePowerSum1 K' T s -
        ((∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime,
            ((p : ℂ) ^ (-s)) ^ 2 / 2) +
          ∑ p ∈ Nat.primesLE ⌊paramY K' T⌋₊, ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊paramY K' T⌋₊),
            ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)) := by
      rw [primePowerSum1_def, hsp]; ring
    have hsq_le : ‖∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime,
        ((p : ℂ) ^ (-s)) ^ 2 / 2‖ ≤ (1 / 2 : ℝ) * Real.log (Real.log T) := by
      have hsub_fin : (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime ⊆
          (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.2 (Nat.floor_mono
          (Real.sqrt_le_iff.2 ⟨h0Y, by nlinarith⟩)))
      calc ‖∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime,
            ((p : ℂ) ^ (-s)) ^ 2 / 2‖
          ≤ ∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime,
              (1 / 2 : ℝ) * ((1 : ℝ) / p) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦
              norm_prime_cpow_sq_div_two_le (Finset.mem_filter.1 hp).2 hs_half)
        _ = (1 / 2 : ℝ) * ∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime,
              (1 : ℝ) / p := by rw [← Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ by positivity)
              (by norm_num)
        _ ≤ (1 / 2 : ℝ) * Real.log (Real.log T) :=
            mul_le_mul_of_nonneg_left hrecY (by norm_num)
    rw [hsub]
    have hhi : ‖∑ p ∈ Nat.primesLE ⌊paramY K' T⌋₊, ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊paramY K' T⌋₊),
        ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)‖ ≤ C₃ :=
      norm_higher_primePowerSum_le (paramY K' T) hs_half
    have h1 := (norm_sub_le _ _).trans (add_le_add hPP1 ((norm_add_le _ _).trans
      (add_le_add hsq_le hhi)))
    linarith
  have hsum2_bd : ‖complexPrimeSum (paramY K' T) (paramX K' T) s‖ ≤
      9.5 * Real.log (Real.log (Real.log T)) := by
    have hcp_add : complexPrimeSum 0 (paramX K' T) s =
        complexPrimeSum 0 (paramY K' T) s + complexPrimeSum (paramY K' T) (paramX K' T) s := by
      obtain ⟨hunion, hdisj⟩ := primes_Iic_eq_union h0Y hYX
      rw [complexPrimeSum_zero_eq, complexPrimeSum_zero_eq, complexPrimeSum_def]
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj]
    have hpp_add := primePowerSum_eq_add h2Y hYX s
    have hspX := primePowerSum_split h0X s
    have hspY := primePowerSum_split h0Y s
    set sqX := ∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramX K' T)⌋₊).filter Nat.Prime,
      ((p : ℂ) ^ (-s)) ^ 2 / 2
    set sqY := ∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime,
      ((p : ℂ) ^ (-s)) ^ 2 / 2
    set hiX := ∑ p ∈ Nat.primesLE ⌊paramX K' T⌋₊, ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊paramX K' T⌋₊),
      ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)
    set hiY := ∑ p ∈ Nat.primesLE ⌊paramY K' T⌋₊, ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊paramY K' T⌋₊),
      ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)
    have hsub : complexPrimeSum (paramY K' T) (paramX K' T) s =
        primePowerSum2 K' T s - ((sqX - sqY) + (hiX - hiY)) := by
      rw [primePowerSum1_def, hspX, hspY, hcp_add] at hpp_add
      linear_combination hpp_add
    have hsub_fin : (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime ⊆
        (Finset.Iic ⌊Real.sqrt (paramX K' T)⌋₊).filter Nat.Prime :=
      Finset.filter_subset_filter _
        (Finset.Iic_subset_Iic.2 (Nat.floor_mono (Real.sqrt_le_sqrt hYX)))
    have hsq_diff : ‖sqX - sqY‖ ≤ (1 / 2 : ℝ) * Real.log (Real.log (Real.log T)) := by
      rw [show sqX - sqY = ∑ p ∈ ((Finset.Iic ⌊Real.sqrt (paramX K' T)⌋₊).filter Nat.Prime) \
          ((Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime),
          ((p : ℂ) ^ (-s)) ^ 2 / 2 from (Finset.sum_sdiff_eq_sub hsub_fin).symm]
      calc ‖∑ p ∈ ((Finset.Iic ⌊Real.sqrt (paramX K' T)⌋₊).filter Nat.Prime) \
            ((Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime),
            ((p : ℂ) ^ (-s)) ^ 2 / 2‖
          ≤ ∑ p ∈ ((Finset.Iic ⌊Real.sqrt (paramX K' T)⌋₊).filter Nat.Prime) \
              ((Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime),
              (1 / 2 : ℝ) * ((1 : ℝ) / p) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦
              norm_prime_cpow_sq_div_two_le (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).2
                hs_half)
        _ = (1 / 2 : ℝ) *
              ((∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramX K' T)⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
                ∑ p ∈ (Finset.Iic ⌊Real.sqrt (paramY K' T)⌋₊).filter Nat.Prime, (1 : ℝ) / p) := by
            rw [← Finset.mul_sum, Finset.sum_sdiff_eq_sub hsub_fin]
        _ ≤ (1 / 2 : ℝ) * Real.log (Real.log (Real.log T)) :=
            mul_le_mul_of_nonneg_left hrec_sq (by norm_num)
    have hhi_diff : ‖hiX - hiY‖ ≤ 2 * C₃ := by
      have h1 : ‖hiX‖ ≤ C₃ := norm_higher_primePowerSum_le (paramX K' T) hs_half
      have h2 : ‖hiY‖ ≤ C₃ := norm_higher_primePowerSum_le (paramY K' T) hs_half
      exact (norm_sub_le hiX hiY).trans (by linarith)
    rw [hsub]
    have h1 := (norm_sub_le _ _).trans
      (add_le_add hPP2 ((norm_add_le _ _).trans (add_le_add hsq_diff hhi_diff)))
    linarith
  exact (hstep s hs hsum1_bd hsum2_bd).2

end

end SelbergCLT

end Papers.arxiv_2212_01411
