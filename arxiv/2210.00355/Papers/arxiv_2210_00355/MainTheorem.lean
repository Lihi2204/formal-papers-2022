module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2210_00355.MainTheorem.Assembly

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2210_00355.Dependence.IndepJoin
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

/-!
# Theorem 1.3 and Remark 1.4: Prescribed Reversible Markov Mixing Rates (Step R)

This module completes the proof of Theorem 1.3 and Remark 1.4 of Richard C. Bradley's paper
*On some possible combinations of mixing rates for strictly stationary, reversible Markov chains*
(`arXiv:2210.00355`), proved under standard Lean axioms, building on and re-exporting
`Papers.arxiv_2210_00355.MainTheorem.Assembly`.

We complete Section 3 Step R on the canonical binary-assembled chain `assembledChain` over
`(ProductOmega, productProb hr0 hr1 hf)`, prove measure-preserving pullback invariance for
stationarity, Markovianity, reversibility, and the three mixing coefficients, transfer the
construction to any atomless standard-Borel probability space `(Ω, P)` via `unitInterval`,
establish both illustrative families of Remark 1.4, and provide concrete intended-domain
non-vacuity witnesses on `(unitInterval, volume)`.

## Main declarations

- `rhoMixingCoeff_assembledChain_eq`, `le_alphaMixingCoeff_assembledChain`,
  `betaMixingCoeff_assembledChain_le`, `alphaMixingCoeff_assembledChain_le_betaMixingCoeff`:
  Step R mixing-rate bounds for `assembledChain`.
- `theorem_1_3_canonical`: canonical `(ProductOmega, productProb)` realization of Theorem 1.3
  together with `ℕ`-valued support and positive point masses.
- `theorem_1_3`, `theorem_1_3_nat_valued`: ambient atomless standard-Borel formulations of
  Theorem 1.3.
- `remark_1_4_example_one`, `remark_1_4_example_two`: Remark 1.4
  stretched-exponential-logarithmic examples with `r = 1` (non-$\rho$-mixing) and `0 < r < 1`
  ($\rho$-mixing).
- `nonvacuity_theorem_1_3_unitInterval`, `nonvacuity_remark_1_4_unitInterval`: concrete
  intended-domain instantiations on `(unitInterval, volume)`.

## Source correspondence

Corresponds to `main.tex` (Theorem 1.3, lines 546–566,
, ; Remark 1.4, lines 576–634, ; Section 3
Step R, lines 1455–1500).

## Formalization Notes

None.
-/

public section

open Asymptotics MeasureTheory Filter ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory ENNReal Function Topology unitInterval

namespace Papers.arxiv_2210_00355

/-! ### 1. Section 3 Step R: Exact $\rho$-Rates and Two-Sided $\alpha$/$\beta$ Bounds -/

section StepR

private lemma iIndep_pastSigma_sup_futureSigma_coordChain {r : ℝ} {f : ℝ → ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (m : ℕ) :
    ProbabilityTheory.iIndep (fun j : ℕ ↦
      pastSigma (coordChain j) 0 ⊔ futureSigma (coordChain j) (m : ℤ))
      (productProb hr0 hr1 hf) := by
  have hind_m : ProbabilityTheory.iIndep
      (fun j : ℕ ↦ MeasurableSpace.comap (fun (x : ProductOmega) (t : ℤ) ↦ coordChain j t x)
        inferInstance)
      (productProb hr0 hr1 hf) :=
    (iIndepFun_coordChain hr0 hr1 hf).iIndep
  refine ProbabilityTheory.iIndep_of_iIndep_of_le hind_m fun j ↦ sup_le ?_ ?_
  · rw [pastSigma_eq_iSup]
    exact iSup₂_le fun k _ ↦ ((measurable_pi_apply k).comp
      (comap_measurable (fun (x : ProductOmega) (t : ℤ) ↦ coordChain j t x))).comap_le
  · rw [futureSigma_eq_iSup]
    exact iSup₂_le fun k _ ↦ ((measurable_pi_apply k).comp
      (comap_measurable (fun (x : ProductOmega) (t : ℤ) ↦ coordChain j t x))).comap_le

/-- Step R(1): exact $\rho$-mixing rate `rhoMixingCoeff assembledChain (productProb hr0 hr1 hf) m
= r ^ m` for every `m ≥ 1`. -/
theorem rhoMixingCoeff_assembledChain_eq {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) {m : ℕ} (hm : 1 ≤ m) :
    rhoMixingCoeff assembledChain (productProb hr0 hr1 hf) m = r ^ m := by
  rw [rhoMixingCoeff_def, pastSigma_assembledChain_eq_iSup 0,
    futureSigma_assembledChain_eq_iSup (m : ℤ),
    rhoDep_iSup_eq_iSup
      (fun j ↦ ProbabilityTheory.pastSigma_le (measurable_coordChain j) 0)
      (fun j ↦ ProbabilityTheory.futureSigma_le (measurable_coordChain j) (m : ℤ))
      (iIndep_pastSigma_sup_futureSigma_coordChain hr0 hr1 hf m)]
  have hterm : ∀ j : ℕ,
      rhoDep (pastSigma (coordChain j) 0) (futureSigma (coordChain j) (m : ℤ))
        (productProb hr0 hr1 hf) = ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) ^ m := fun j ↦ by
    rw [← rhoMixingCoeff_def]
    exact (satisfiesCondS_coordChain hr0 hr1 hf j).rhoMixingCoeff_eq
      (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j) (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j) hm
  simp_rw [hterm]
  exact iSup_two_rpow_scaffS_pow_eq hr0 hr1 hf hm

/-- Step R(2): strong-mixing lower bound `(1 / 2) * r ^ m * f m ≤ alphaMixingCoeff assembledChain
(productProb hr0 hr1 hf) m` for every `m ≥ 1`. -/
theorem le_alphaMixingCoeff_assembledChain {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * r ^ m * f (m : ℝ) ≤
      alphaMixingCoeff assembledChain (productProb hr0 hr1 hf) m := by
  obtain ⟨j, hj⟩ := exists_rpow_mul_le_two_rpow_scaff hr0 hr1 hf (Nat.cast_nonneg m)
  rw [Real.rpow_natCast, Real.rpow_natCast] at hj
  have h_coord : ((2 : ℝ) ^ (scaffA hr0 hr1 hf j)) * ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) ^ m / 2 ≤
      alphaMixingCoeff (coordChain j) (productProb hr0 hr1 hf) m :=
    (satisfiesCondS_coordChain hr0 hr1 hf j).le_alphaMixingCoeff
      (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j) (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j) hm
  have h_mono : alphaMixingCoeff (coordChain j) (productProb hr0 hr1 hf) m ≤
      alphaMixingCoeff assembledChain (productProb hr0 hr1 hf) m := by
    rw [alphaMixingCoeff_def, alphaMixingCoeff_def, pastSigma_assembledChain_eq_iSup 0,
      futureSigma_assembledChain_eq_iSup (m : ℤ)]
    exact alphaDep_le_alphaDep_iSup (fun i ↦ pastSigma (coordChain i) 0)
      (fun i ↦ futureSigma (coordChain i) (m : ℤ)) j
  linarith

/-- Step R(3): absolute-regularity upper bound `betaMixingCoeff assembledChain
(productProb hr0 hr1 hf) m ≤ 12 * r ^ m * f m` for every `m ≥ 1`. -/
theorem betaMixingCoeff_assembledChain_le {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) {m : ℕ} (hm : 1 ≤ m) :
    betaMixingCoeff assembledChain (productProb hr0 hr1 hf) m ≤
      12 * r ^ m * f (m : ℝ) := by
  have hterm : ∀ j : ℕ,
      betaDep (pastSigma (coordChain j) 0) (futureSigma (coordChain j) (m : ℤ))
        (productProb hr0 hr1 hf) ≤
        2 * ((2 : ℝ) ^ (scaffA hr0 hr1 hf j) * ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) ^ m) := by
    intro j
    rw [← betaMixingCoeff_def, ← mul_assoc]
    exact (satisfiesCondS_coordChain hr0 hr1 hf j).betaMixingCoeff_le
      (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j) (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j) hm
  have hsum_maj : Summable fun j : ℕ ↦
      2 * ((2 : ℝ) ^ (scaffA hr0 hr1 hf j) * ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) ^ m) := by
    have hsm := summable_two_rpow_scaff hr0 hr1 hf (Nat.cast_nonneg m)
    simp_rw [Real.rpow_natCast] at hsm
    exact hsm.mul_left 2
  have hsum_beta : Summable fun j : ℕ ↦
      betaDep (pastSigma (coordChain j) 0) (futureSigma (coordChain j) (m : ℤ))
        (productProb hr0 hr1 hf) :=
    Summable.of_nonneg_of_le (fun _ ↦ betaDep_nonneg _ _ _) hterm hsum_maj
  have h_subadd : betaMixingCoeff assembledChain (productProb hr0 hr1 hf) m ≤
      ∑' j : ℕ, betaDep (pastSigma (coordChain j) 0) (futureSigma (coordChain j) (m : ℤ))
        (productProb hr0 hr1 hf) := by
    rw [betaMixingCoeff_def, pastSigma_assembledChain_eq_iSup 0,
      futureSigma_assembledChain_eq_iSup (m : ℤ)]
    exact betaDep_iSup_le_tsum
      (fun j ↦ ProbabilityTheory.pastSigma_le (measurable_coordChain j) 0)
      (fun j ↦ ProbabilityTheory.futureSigma_le (measurable_coordChain j) (m : ℤ))
      (iIndep_pastSigma_sup_futureSigma_coordChain hr0 hr1 hf m) hsum_beta
  have h_tsum_le : ∑' j : ℕ,
      betaDep (pastSigma (coordChain j) 0) (futureSigma (coordChain j) (m : ℤ))
        (productProb hr0 hr1 hf) ≤
      2 * ∑' j : ℕ, (2 : ℝ) ^ (scaffA hr0 hr1 hf j) * ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) ^ m := by
    rw [← tsum_mul_left]
    exact hsum_beta.tsum_le_tsum hterm hsum_maj
  have h_claimN := tsum_two_rpow_scaff_le hr0 hr1 hf (Nat.cast_nonneg m)
  simp_rw [Real.rpow_natCast] at h_claimN
  linarith

/-- Comparison `alphaMixingCoeff ≤ betaMixingCoeff` for `assembledChain`. -/
theorem alphaMixingCoeff_assembledChain_le_betaMixingCoeff {r : ℝ} {f : ℝ → ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (m : ℕ) :
    alphaMixingCoeff assembledChain (productProb hr0 hr1 hf) m ≤
      betaMixingCoeff assembledChain (productProb hr0 hr1 hf) m := by
  have h2 := two_mul_alphaMixingCoeff_le_betaMixingCoeff
    (P := productProb hr0 hr1 hf) measurable_assembledChain m
  have hnn := alphaMixingCoeff_nonneg assembledChain (productProb hr0 hr1 hf) m
  linarith

end StepR

/-! ### 2. Measure-Preserving Pullback Invariance and Standard-Borel Transport -/

section PullbackTransport

private lemma pastSigma_comp_eq {Ω Ω₀ E : Type*} [MeasurableSpace E]
    (X : ℤ → Ω₀ → E) (φ : Ω → Ω₀) (t : ℤ) :
    pastSigma (fun k ω ↦ X k (φ ω)) t = (pastSigma X t).comap φ := by
  rw [pastSigma_eq_iSup, pastSigma_eq_iSup, MeasurableSpace.comap_iSup]
  refine iSup_congr fun k ↦ ?_
  by_cases hk : k ≤ t
  · simp [hk, rvSigma_def, MeasurableSpace.comap_comp]; rfl
  · simp [hk]

private lemma futureSigma_comp_eq {Ω Ω₀ E : Type*} [MeasurableSpace E]
    (X : ℤ → Ω₀ → E) (φ : Ω → Ω₀) (t : ℤ) :
    futureSigma (fun k ω ↦ X k (φ ω)) t = (futureSigma X t).comap φ := by
  rw [futureSigma_eq_iSup, futureSigma_eq_iSup, MeasurableSpace.comap_iSup]
  refine iSup_congr fun k ↦ ?_
  by_cases hk : t ≤ k
  · simp [hk, rvSigma_def, MeasurableSpace.comap_comp]; rfl
  · simp [hk]

/-- Pulling back a countable-state process along any function preserves `IsCountableState`. -/
lemma isCountableState_comp {Ω Ω₀ E : Type*} {X : ℤ → Ω₀ → E} (hX : IsCountableState X)
    (φ : Ω → Ω₀) :
    IsCountableState (fun k ω ↦ X k (φ ω)) :=
  let ⟨S, hSc, hmem⟩ := hX
  ⟨S, hSc, fun k ω ↦ hmem k (φ ω)⟩

/-- Pulling back a strictly stationary process along a measure-preserving map preserves strict
stationarity. -/
theorem isStrictlyStationary_comp_measurePreserving {Ω Ω₀ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] [MeasurableSpace E] {P : Measure Ω} {P₀ : Measure Ω₀}
    {φ : Ω → Ω₀} (hφ : MeasurePreserving φ P P₀) {X : ℤ → Ω₀ → E}
    (hX : IsStrictlyStationary X P₀) :
    IsStrictlyStationary (fun k ω ↦ X k (φ ω)) P := by
  rw [isStrictlyStationary_iff_map_shift] at hX ⊢
  refine ⟨fun k ↦ (hX.1 k).comp hφ.measurable, fun s ↦ ?_⟩
  have htraj : ∀ r : ℤ, (fun ω k ↦ X (k + r) (φ ω)) = (fun ω₀ k ↦ X (k + r) ω₀) ∘ φ :=
    fun _ ↦ rfl
  rw [htraj s, ← Measure.map_map (Measurable.of_eval fun k ↦ hX.1 (k + s)) hφ.measurable,
    hφ.map_eq, hX.2 s, ← hφ.map_eq,
    Measure.map_map (Measurable.of_eval fun k ↦ hX.1 k) hφ.measurable]
  rfl

/-- Pulling back a reversible process along a measure-preserving map preserves `IsReversible`. -/
theorem isReversible_comp_measurePreserving {Ω Ω₀ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] [MeasurableSpace E] {P : Measure Ω} {P₀ : Measure Ω₀}
    {φ : Ω → Ω₀} (hφ : MeasurePreserving φ P P₀) {X : ℤ → Ω₀ → E}
    (hX : IsReversible X P₀) :
    IsReversible (fun k ω ↦ X k (φ ω)) P := by
  refine ⟨fun k ↦ (hX.1 k).comp hφ.measurable, ?_⟩
  have hrev : (fun ω k ↦ X (-k) (φ ω)) = (fun ω₀ k ↦ X (-k) ω₀) ∘ φ := rfl
  have hfwd : (fun ω k ↦ X k (φ ω)) = (fun ω₀ k ↦ X k ω₀) ∘ φ := rfl
  rw [hrev, hfwd, ← Measure.map_map (Measurable.of_eval fun k ↦ hX.1 (-k)) hφ.measurable,
    hφ.map_eq, hX.2, ← hφ.map_eq, Measure.map_map (Measurable.of_eval hX.1) hφ.measurable]

/-- Pulling back a measurable process along a measure-preserving map preserves
`alphaMixingCoeff`. -/
theorem alphaMixingCoeff_comp_measurePreserving {Ω Ω₀ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] [MeasurableSpace E] {P : Measure Ω} {P₀ : Measure Ω₀}
    [IsFiniteMeasure P] {φ : Ω → Ω₀} (hφ : MeasurePreserving φ P P₀) {X : ℤ → Ω₀ → E}
    (hX : ∀ k : ℤ, Measurable (X k)) (n : ℕ) :
    alphaMixingCoeff (fun k ω ↦ X k (φ ω)) P n = alphaMixingCoeff X P₀ n := by
  rw [alphaMixingCoeff_def, alphaMixingCoeff_def, pastSigma_comp_eq, futureSigma_comp_eq,
    alphaDep_comap (ProbabilityTheory.pastSigma_le hX 0)
      (ProbabilityTheory.futureSigma_le hX (n : ℤ)) hφ.measurable,
    hφ.map_eq]

/-- Pulling back a measurable process along a measure-preserving map preserves
`betaMixingCoeff`. -/
theorem betaMixingCoeff_comp_measurePreserving {Ω Ω₀ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] [MeasurableSpace E] {P : Measure Ω} {P₀ : Measure Ω₀}
    [IsFiniteMeasure P] {φ : Ω → Ω₀} (hφ : MeasurePreserving φ P P₀) {X : ℤ → Ω₀ → E}
    (hX : ∀ k : ℤ, Measurable (X k)) (n : ℕ) :
    betaMixingCoeff (fun k ω ↦ X k (φ ω)) P n = betaMixingCoeff X P₀ n := by
  rw [betaMixingCoeff_def, betaMixingCoeff_def, pastSigma_comp_eq, futureSigma_comp_eq,
    betaDep_comap (ProbabilityTheory.pastSigma_le hX 0)
      (ProbabilityTheory.futureSigma_le hX (n : ℤ)) hφ.measurable,
    hφ.map_eq]

/-- Pulling back a measurable process along a measure-preserving map preserves
`rhoMixingCoeff`. -/
theorem rhoMixingCoeff_comp_measurePreserving {Ω Ω₀ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] [MeasurableSpace E] {P : Measure Ω} {P₀ : Measure Ω₀}
    [IsFiniteMeasure P] {φ : Ω → Ω₀} (hφ : MeasurePreserving φ P P₀) {X : ℤ → Ω₀ → E}
    (hX : ∀ k : ℤ, Measurable (X k)) (n : ℕ) :
    rhoMixingCoeff (fun k ω ↦ X k (φ ω)) P n = rhoMixingCoeff X P₀ n := by
  rw [rhoMixingCoeff_def, rhoMixingCoeff_def, pastSigma_comp_eq, futureSigma_comp_eq,
    rhoDep_comap (ProbabilityTheory.pastSigma_le hX 0)
      (ProbabilityTheory.futureSigma_le hX (n : ℤ)) hφ.measurable,
    hφ.map_eq]

private lemma exists_measurePreserving_productProb {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    ∃ φ : Ω → ProductOmega, MeasurePreserving φ P (productProb hr0 hr1 hf) := by
  obtain ⟨f₁, _, hf₁, _, _, _⟩ := MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval P
  have _ : StandardBorelSpace ProductOmega := standardBorelSpace_productOmega
  obtain ⟨_, g₂, _, hg₂, _, _⟩ :=
    MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval (productProb hr0 hr1 hf)
  exact ⟨g₂ ∘ f₁, hg₂.comp hf₁⟩

end PullbackTransport

/-! ### 3. Theorem 1.3 and Remark 1.4 -/

section MainTheorems

/-- Canonical `(ProductOmega, productProb)` realization of a strictly stationary, countable-state,
reversible Markov chain taking values in `ℕ ⊆ ℝ` with strictly positive point masses and
prescribed $\rho$-, $\alpha$-, and $\beta$-mixing bounds. -/
theorem theorem_1_3_canonical {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    IsStrictlyStationary assembledChain (productProb hr0 hr1 hf) ∧
      IsCountableState assembledChain ∧
      IsMarkovChain assembledChain (productProb hr0 hr1 hf) ∧
      IsReversible assembledChain (productProb hr0 hr1 hf) ∧
      (∀ (k : ℤ) (x : ProductOmega), ∃ m : ℕ, assembledChain k x = (m : ℝ)) ∧
      (∀ (k : ℤ) (m : ℕ),
        0 < (productProb hr0 hr1 hf).real {x | assembledChain k x = (m : ℝ)}) ∧
      ∀ n : ℕ, 1 ≤ n →
        rhoMixingCoeff assembledChain (productProb hr0 hr1 hf) n = r ^ n ∧
          (1 / 2 : ℝ) * r ^ n * f (n : ℝ) ≤
            alphaMixingCoeff assembledChain (productProb hr0 hr1 hf) n ∧
          alphaMixingCoeff assembledChain (productProb hr0 hr1 hf) n ≤
            betaMixingCoeff assembledChain (productProb hr0 hr1 hf) n ∧
          betaMixingCoeff assembledChain (productProb hr0 hr1 hf) n ≤ 12 * r ^ n * f (n : ℝ) :=
  ⟨isStrictlyStationary_assembledChain hr0 hr1 hf,
    isCountableState_assembledChain,
    isMarkovChain_assembledChain hr0 hr1 hf,
    isReversible_assembledChain hr0 hr1 hf,
    assembledChain_mem_nat,
    assembledChain_prob_pos hr0 hr1 hf,
    fun _ hn ↦ ⟨rhoMixingCoeff_assembledChain_eq hr0 hr1 hf hn,
      le_alphaMixingCoeff_assembledChain hr0 hr1 hf hn,
      alphaMixingCoeff_assembledChain_le_betaMixingCoeff hr0 hr1 hf _,
      betaMixingCoeff_assembledChain_le hr0 hr1 hf hn⟩⟩

/-- Strengthening to explicit `ℕ`-valued state space and positive point masses `P(X_k = m) > 0`
for all `m : ℕ` on any atomless standard-Borel probability space `(Ω, P)`. -/
theorem theorem_1_3_nat_valued {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    ∃ X : ℤ → Ω → ℝ,
      IsStrictlyStationary X P ∧ IsCountableState X ∧ IsMarkovChain X P ∧ IsReversible X P ∧
        (∀ (k : ℤ) (ω : Ω), ∃ m : ℕ, X k ω = (m : ℝ)) ∧
        (∀ (k : ℤ) (m : ℕ), 0 < P.real {ω | X k ω = (m : ℝ)}) ∧
        ∀ n : ℕ, 1 ≤ n →
          rhoMixingCoeff X P n = r ^ n ∧
            (1 / 2 : ℝ) * r ^ n * f (n : ℝ) ≤ alphaMixingCoeff X P n ∧
            alphaMixingCoeff X P n ≤ betaMixingCoeff X P n ∧
            betaMixingCoeff X P n ≤ 12 * r ^ n * f (n : ℝ) := by
  obtain ⟨φ, hφ⟩ := exists_measurePreserving_productProb P hr0 hr1 hf
  obtain ⟨hstat, hcnt, hmc, hrev, hnat, hpos, hmix⟩ := theorem_1_3_canonical hr0 hr1 hf
  refine ⟨fun k ω ↦ assembledChain k (φ ω),
    isStrictlyStationary_comp_measurePreserving hφ hstat,
    isCountableState_comp hcnt φ,
    hmc.comp_measurePreserving hφ,
    isReversible_comp_measurePreserving hφ hrev,
    fun k ω ↦ hnat k (φ ω), fun k m ↦ ?_, fun n hn ↦ ?_⟩
  · have hm : MeasurableSet {x : ProductOmega | assembledChain k x = (m : ℝ)} :=
      (measurable_assembledChain k) (measurableSet_singleton (m : ℝ))
    have hpre : {ω : Ω | assembledChain k (φ ω) = (m : ℝ)} =
        φ ⁻¹' {x : ProductOmega | assembledChain k x = (m : ℝ)} := rfl
    rw [hpre, hφ.measureReal_preimage hm.nullMeasurableSet]
    exact hpos k m
  · rw [rhoMixingCoeff_comp_measurePreserving hφ measurable_assembledChain n,
      alphaMixingCoeff_comp_measurePreserving hφ measurable_assembledChain n,
      betaMixingCoeff_comp_measurePreserving hφ measurable_assembledChain n]
    exact hmix n hn

/-- For every `r ∈ (0, 1]` and every admissible mixing-rate function `f`, any atomless
standard-Borel probability space `(Ω, P)` carries a strictly stationary, countable-state, reversible
Markov chain `X` satisfying `rhoMixingCoeff X P n = r ^ n` and
`(1 / 2) * r ^ n * f n ≤ alphaMixingCoeff X P n ≤ betaMixingCoeff X P n ≤ 12 * r ^ n * f n`
for every `n ≥ 1`. -/
theorem theorem_1_3 {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    ∃ X : ℤ → Ω → ℝ,
      IsStrictlyStationary X P ∧ IsCountableState X ∧ IsMarkovChain X P ∧ IsReversible X P ∧
        ∀ n : ℕ, 1 ≤ n →
          rhoMixingCoeff X P n = r ^ n ∧
            (1 / 2 : ℝ) * r ^ n * f (n : ℝ) ≤ alphaMixingCoeff X P n ∧
            alphaMixingCoeff X P n ≤ betaMixingCoeff X P n ∧
            betaMixingCoeff X P n ≤ 12 * r ^ n * f (n : ℝ) := by
  obtain ⟨X, hstat, hcnt, hmc, hrev, _, _, hmix⟩ :=
    theorem_1_3_nat_valued P hr0 hr1 hf
  exact ⟨X, hstat, hcnt, hmc, hrev, hmix⟩

private lemma isBigO_asymp_of_two_sided_bounds {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r)
    (hf : IsAdmissibleRateFun f) {u : ℕ → ℝ}
    (hu_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ u n)
    (hu_lo : ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * r ^ n * f (n : ℝ) ≤ u n)
    (hu_hi : ∀ n : ℕ, 1 ≤ n → u n ≤ 12 * r ^ n * f (n : ℝ)) :
    u =O[atTop] (fun n : ℕ ↦ r ^ n * f (n : ℝ)) ∧
      (fun n : ℕ ↦ r ^ n * f (n : ℝ)) =O[atTop] u := by
  refine ⟨IsBigO.of_bound 12 ?_, IsBigO.of_bound 2 ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < r ^ n * f (n : ℝ) :=
      mul_pos (pow_pos hr0 n) (hf.pos (Nat.cast_nonneg n))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hu_nn n hn), abs_of_pos hpos]
    exact (hu_hi n hn).trans_eq (by ring)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < r ^ n * f (n : ℝ) :=
      mul_pos (pow_pos hr0 n) (hf.pos (Nat.cast_nonneg n))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg (hu_nn n hn)]
    linarith [hu_lo n hn]

private lemma isAbsolutelyRegular_of_rate_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℤ → Ω → ℝ}
    {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (hbeta : ∀ n : ℕ, 1 ≤ n → betaMixingCoeff X P n ≤ 12 * r ^ n * f (n : ℝ)) :
    IsAbsolutelyRegular X P := by
  rw [isAbsolutelyRegular_iff]
  have hf_nat : Tendsto (fun n : ℕ ↦ 12 * f (n : ℝ)) atTop (𝓝 0) := by
    simpa using (hf.tendsto_zero.comp tendsto_natCast_atTop_atTop).const_mul (12 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ betaMixingCoeff_nonneg X P n) ?_ hf_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1
  have hfn : 0 ≤ f (n : ℝ) := (hf.pos (Nat.cast_nonneg n)).le
  calc
    betaMixingCoeff X P n ≤ 12 * r ^ n * f (n : ℝ) := hbeta n hn
    _ = 12 * (r ^ n * f (n : ℝ)) := by ring
    _ ≤ 12 * (1 * f (n : ℝ)) := by gcongr
    _ = 12 * f (n : ℝ) := by rw [one_mul]

/-- Non-$\rho$-mixing stretched-exponential-logarithmic realization (`r = 1`): for `0 < a < 1`,
`q > 0`, and `b, c : ℝ`, any atomless standard-Borel probability space `(Ω, P)` carries a strictly
stationary, countable-state, reversible Markov chain that fails $\rho$-mixing (`rhoMixingCoeff X
P n = 1` for all `n ≥ 1`) while satisfying strong mixing and absolute regularity with exact rate
`exp (-q * n ^ a) * n ^ b * (log n) ^ c`. -/
theorem remark_1_4_example_one {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {a q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hq : 0 < q) (b c : ℝ) :
    ∃ X : ℤ → Ω → ℝ,
      IsStrictlyStationary X P ∧ IsCountableState X ∧ IsMarkovChain X P ∧ IsReversible X P ∧
        (∀ n : ℕ, 1 ≤ n → rhoMixingCoeff X P n = 1) ∧
        ¬ IsRhoMixing X P ∧
        IsStrongMixing X P ∧
        IsAbsolutelyRegular X P ∧
        (∀ n : ℕ, 1 ≤ n → 0 < alphaMixingCoeff X P n ∧ 0 < betaMixingCoeff X P n) ∧
        IsAsympEquiv (alphaMixingCoeff X P) (betaMixingCoeff X P) ∧
        (alphaMixingCoeff X P) =O[atTop] (fun n : ℕ ↦ kestenOBrienEta a q b c n) ∧
        (fun n : ℕ ↦ kestenOBrienEta a q b c n) =O[atTop] (alphaMixingCoeff X P) ∧
        (betaMixingCoeff X P) =O[atTop] (fun n : ℕ ↦ kestenOBrienEta a q b c n) ∧
        (fun n : ℕ ↦ kestenOBrienEta a q b c n) =O[atTop] (betaMixingCoeff X P) := by
  obtain ⟨T, _, hf_adm, hf_O_eta, heta_O_f⟩ :=
    exists_admissible_kestenOBrienEta ha0 ha1 hq b c
  let f : ℝ → ℝ := fun x ↦ kestenOBrienEta a q b c (T + x)
  obtain ⟨X, hstat, hcnt, hmc, hrev, hmix⟩ := theorem_1_3 P zero_lt_one le_rfl hf_adm
  have hrho : ∀ n : ℕ, 1 ≤ n → rhoMixingCoeff X P n = 1 := fun n hn ↦ by
    simpa using (hmix n hn).1
  have hnot_rho : ¬ IsRhoMixing X P := fun hlim ↦ by
    have htend1 : Tendsto (rhoMixingCoeff X P) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hrho n hn).symm)
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique htend1 hlim
    norm_num at h10
  have hbeta_mix : IsAbsolutelyRegular X P :=
    isAbsolutelyRegular_of_rate_bound zero_lt_one le_rfl hf_adm fun n hn ↦ (hmix n hn).2.2.2
  have halpha_mix : IsStrongMixing X P := hbeta_mix.isStrongMixing hmc.measurable
  have hpos_ab : ∀ n : ℕ, 1 ≤ n → 0 < alphaMixingCoeff X P n ∧ 0 < betaMixingCoeff X P n :=
    fun n hn ↦ by
      have hfpos : 0 < f (n : ℝ) := hf_adm.pos (Nat.cast_nonneg n)
      have hlo := (hmix n hn).2.1
      have hab := (hmix n hn).2.2.1
      simp only [one_pow, mul_one] at hlo
      have ha : 0 < alphaMixingCoeff X P n := (mul_pos (by norm_num) hfpos).trans_le hlo
      exact ⟨ha, ha.trans_le hab⟩
  obtain ⟨halpha_O_f, hf_O_alpha⟩ := isBigO_asymp_of_two_sided_bounds (r := 1) zero_lt_one
    hf_adm (fun n _ ↦ alphaMixingCoeff_nonneg X P n)
    (fun n hn ↦ (hmix n hn).2.1) (fun n hn ↦ (hmix n hn).2.2.1.trans (hmix n hn).2.2.2)
  obtain ⟨hbeta_O_f, hf_O_beta⟩ := isBigO_asymp_of_two_sided_bounds (r := 1) zero_lt_one
    hf_adm (fun n _ ↦ betaMixingCoeff_nonneg X P n)
    (fun n hn ↦ (hmix n hn).2.1.trans (hmix n hn).2.2.1) (fun n hn ↦ (hmix n hn).2.2.2)
  simp only [one_pow, one_mul] at halpha_O_f hf_O_alpha hbeta_O_f hf_O_beta
  have heq_ab : IsAsympEquiv (alphaMixingCoeff X P) (betaMixingCoeff X P) :=
    ⟨fun n hn ↦ (hpos_ab n hn).1, fun n hn ↦ (hpos_ab n hn).2,
      halpha_O_f.trans hf_O_beta, hbeta_O_f.trans hf_O_alpha⟩
  exact ⟨X, hstat, hcnt, hmc, hrev, hrho, hnot_rho, halpha_mix, hbeta_mix, hpos_ab, heq_ab,
    halpha_O_f.trans hf_O_eta, heta_O_f.trans hf_O_alpha,
    hbeta_O_f.trans hf_O_eta, heta_O_f.trans hf_O_beta⟩

/-- Stretched-exponential-logarithmic realization with geometric $\rho$-decay (`0 < r < 1`): for
`0 < r < 1`, `0 < a < 1`, `q > 0`, and `b, c : ℝ`, any atomless standard-Borel probability space
`(Ω, P)` carries a strictly stationary, countable-state, reversible Markov chain that is
$\rho$-mixing with `rhoMixingCoeff X P n = r ^ n` and strongly mixing and absolutely regular with
exact rate `r ^ n * exp (-q * n ^ a) * n ^ b * (log n) ^ c`. -/
theorem remark_1_4_example_two {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {r a q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha0 : 0 < a) (ha1 : a < 1) (hq : 0 < q)
    (b c : ℝ) :
    ∃ X : ℤ → Ω → ℝ,
      IsStrictlyStationary X P ∧ IsCountableState X ∧ IsMarkovChain X P ∧ IsReversible X P ∧
        (∀ n : ℕ, 1 ≤ n → rhoMixingCoeff X P n = r ^ n) ∧
        IsRhoMixing X P ∧
        IsStrongMixing X P ∧
        IsAbsolutelyRegular X P ∧
        (∀ n : ℕ, 1 ≤ n → 0 < alphaMixingCoeff X P n ∧ 0 < betaMixingCoeff X P n) ∧
        IsAsympEquiv (alphaMixingCoeff X P) (betaMixingCoeff X P) ∧
        (alphaMixingCoeff X P) =O[atTop] (fun n : ℕ ↦ r ^ n * kestenOBrienEta a q b c n) ∧
        (fun n : ℕ ↦ r ^ n * kestenOBrienEta a q b c n) =O[atTop] (alphaMixingCoeff X P) ∧
        (betaMixingCoeff X P) =O[atTop] (fun n : ℕ ↦ r ^ n * kestenOBrienEta a q b c n) ∧
        (fun n : ℕ ↦ r ^ n * kestenOBrienEta a q b c n) =O[atTop] (betaMixingCoeff X P) := by
  obtain ⟨T, _, hf_adm, hf_O_eta, heta_O_f⟩ :=
    exists_admissible_kestenOBrienEta ha0 ha1 hq b c
  let f : ℝ → ℝ := fun x ↦ kestenOBrienEta a q b c (T + x)
  obtain ⟨X, hstat, hcnt, hmc, hrev, hmix⟩ := theorem_1_3 P hr0 hr1.le hf_adm
  have hrho : ∀ n : ℕ, 1 ≤ n → rhoMixingCoeff X P n = r ^ n := fun n hn ↦ (hmix n hn).1
  have hrho_mix : IsRhoMixing X P := by
    rw [isRhoMixing_iff]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).congr'
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hrho n hn).symm)
  have hbeta_mix : IsAbsolutelyRegular X P :=
    isAbsolutelyRegular_of_rate_bound hr0 hr1.le hf_adm fun n hn ↦ (hmix n hn).2.2.2
  have halpha_mix : IsStrongMixing X P := hbeta_mix.isStrongMixing hmc.measurable
  have hpos_ab : ∀ n : ℕ, 1 ≤ n → 0 < alphaMixingCoeff X P n ∧ 0 < betaMixingCoeff X P n :=
    fun n hn ↦ by
      have hfpos : 0 < f (n : ℝ) := hf_adm.pos (Nat.cast_nonneg n)
      have hrn_pos : 0 < r ^ n := pow_pos hr0 n
      have hlo := (hmix n hn).2.1
      have hab := (hmix n hn).2.2.1
      have ha : 0 < alphaMixingCoeff X P n :=
        (mul_pos (mul_pos (by norm_num) hrn_pos) hfpos).trans_le hlo
      exact ⟨ha, ha.trans_le hab⟩
  obtain ⟨halpha_O_f, hf_O_alpha⟩ := isBigO_asymp_of_two_sided_bounds hr0 hf_adm
    (fun n _ ↦ alphaMixingCoeff_nonneg X P n)
    (fun n hn ↦ (hmix n hn).2.1) (fun n hn ↦ (hmix n hn).2.2.1.trans (hmix n hn).2.2.2)
  obtain ⟨hbeta_O_f, hf_O_beta⟩ := isBigO_asymp_of_two_sided_bounds hr0 hf_adm
    (fun n _ ↦ betaMixingCoeff_nonneg X P n)
    (fun n hn ↦ (hmix n hn).2.1.trans (hmix n hn).2.2.1) (fun n hn ↦ (hmix n hn).2.2.2)
  have hr_refl : (fun n : ℕ ↦ r ^ n) =O[atTop] (fun n : ℕ ↦ r ^ n) := isBigO_refl _ _
  have hrf_O_reta := hr_refl.mul hf_O_eta
  have hreta_O_rf := hr_refl.mul heta_O_f
  have heq_ab : IsAsympEquiv (alphaMixingCoeff X P) (betaMixingCoeff X P) :=
    ⟨fun n hn ↦ (hpos_ab n hn).1, fun n hn ↦ (hpos_ab n hn).2,
      halpha_O_f.trans hf_O_beta, hbeta_O_f.trans hf_O_alpha⟩
  exact ⟨X, hstat, hcnt, hmc, hrev, hrho, hrho_mix, halpha_mix, hbeta_mix, hpos_ab, heq_ab,
    halpha_O_f.trans hrf_O_reta, hreta_O_rf.trans hf_O_alpha,
    hbeta_O_f.trans hrf_O_reta, hreta_O_rf.trans hf_O_beta⟩

end MainTheorems

/-! ### 4. Concrete Intended-Domain Non-Vacuity on `([0, 1], volume)` -/

section NonVacuity

/-- Concrete intended-domain non-vacuity witness on `(unitInterval, volume)` with `r = 1 / 2`
and a stretched-exponential admissible rate function `x ↦ exp (-(T + x) ^ (1 / 2))`. -/
theorem nonvacuity_theorem_1_3_unitInterval :
    ∃ (f : ℝ → ℝ) (X : ℤ → I → ℝ),
      IsAdmissibleRateFun f ∧
      IsStrictlyStationary X (volume : Measure I) ∧
      IsCountableState X ∧
      IsMarkovChain X (volume : Measure I) ∧
      IsReversible X (volume : Measure I) ∧
      (∀ (k : ℤ) (m : ℕ), 0 < (volume : Measure I).real {t | X k t = (m : ℝ)}) ∧
      ∀ n : ℕ, 1 ≤ n →
        rhoMixingCoeff X (volume : Measure I) n = (1 / 2 : ℝ) ^ n ∧
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * f (n : ℝ) ≤ alphaMixingCoeff X (volume : Measure I) n ∧
          alphaMixingCoeff X (volume : Measure I) n ≤ betaMixingCoeff X (volume : Measure I) n ∧
          betaMixingCoeff X (volume : Measure I) n ≤ 12 * (1 / 2 : ℝ) ^ n * f (n : ℝ) := by
  have hsb : StandardBorelSpace I := @standardBorel_of_polish I _ _ _ isClosed_Icc.polishSpace
  obtain ⟨T, _, hf_adm, _, _⟩ :=
    exists_admissible_kestenOBrienEta (a := (1 / 2 : ℝ)) (q := 1) (by norm_num) (by norm_num)
      zero_lt_one 0 0
  obtain ⟨X, hstat, hcnt, hmc, hrev, _, hpos, hmix⟩ :=
    @theorem_1_3_nat_valued I _ hsb (volume : Measure I) _ _ (1 / 2 : ℝ) _
      (by norm_num) (by norm_num) hf_adm
  exact ⟨_, X, hf_adm, hstat, hcnt, hmc, hrev, hpos, hmix⟩

/-- Concrete intended-domain non-vacuity witness for both stretched-exponential-logarithmic regimes
(`r = 1` non-$\rho$-mixing and `r = 1 / 2` $\rho$-mixing) on `(unitInterval, volume)` with
parameters `a = 1 / 2`, `q = 1`, `b = 1`, and `c = 1`. -/
theorem nonvacuity_remark_1_4_unitInterval :
    (∃ X₁ : ℤ → I → ℝ,
      IsStrictlyStationary X₁ (volume : Measure I) ∧
      IsMarkovChain X₁ (volume : Measure I) ∧
      IsReversible X₁ (volume : Measure I) ∧
      ¬ IsRhoMixing X₁ (volume : Measure I) ∧
      IsStrongMixing X₁ (volume : Measure I) ∧
      IsAbsolutelyRegular X₁ (volume : Measure I)) ∧
    (∃ X₂ : ℤ → I → ℝ,
      IsStrictlyStationary X₂ (volume : Measure I) ∧
      IsMarkovChain X₂ (volume : Measure I) ∧
      IsReversible X₂ (volume : Measure I) ∧
      IsRhoMixing X₂ (volume : Measure I) ∧
      IsStrongMixing X₂ (volume : Measure I) ∧
      IsAbsolutelyRegular X₂ (volume : Measure I)) := by
  have hsb : StandardBorelSpace I := @standardBorel_of_polish I _ _ _ isClosed_Icc.polishSpace
  obtain ⟨X₁, hstat₁, _, hmc₁, hrev₁, _, hnot_rho₁, hα₁, hβ₁, _⟩ :=
    @remark_1_4_example_one I _ hsb (volume : Measure I) _ _ (1 / 2 : ℝ) 1
      (by norm_num) (by norm_num) zero_lt_one 1 1
  obtain ⟨X₂, hstat₂, _, hmc₂, hrev₂, _, hρ₂, hα₂, hβ₂, _⟩ :=
    @remark_1_4_example_two I _ hsb (volume : Measure I) _ _ (1 / 2 : ℝ) (1 / 2 : ℝ) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one 1 1
  exact ⟨⟨X₁, hstat₁, hmc₁, hrev₁, hnot_rho₁, hα₁, hβ₁⟩,
    ⟨X₂, hstat₂, hmc₂, hrev₂, hρ₂, hα₂, hβ₂⟩⟩

end NonVacuity

end Papers.arxiv_2210_00355
