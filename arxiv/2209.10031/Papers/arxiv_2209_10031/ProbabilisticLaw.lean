module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumaila Dembele, Gane Samb Lo, "The exact
   probability law for the approximated similarity from the Minhashing method",
   arXiv:2209.10031v2, https://arxiv.org/abs/2209.10031v2, DOI:
   https://doi.org/10.16929/as/2017.1199.100. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10031.Defs
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.HasLaw

/-!
# Exact Probability Law, Moments, and CLT for MinHash Similarity

Formalizes Sections 3.IV.B and 3.IV.C (except the general collision bounds and remark, which lie
in `GeneralAndMax`) of Dembele and Lo (`arXiv:2209.10031`) under standard Lean axioms: exact
coordinatewise and conditional/averaged Binomial laws for affine mod-`n` MinHash signatures
(Section 3.IV.B), general independent-permutation signature laws, exact `1 / #U` / `jaccardSim`
match probability under uniform random permutations, Binomial PMF, exact moments, Chebyshev
bound, Gaussian CLT, and `1 / √k` confidence intervals (Section 3.IV.C).

## Main declarations

- `Papers.«arxiv-2209.10031».hasLaw_matchCount_binomial_of_iIndepFun`,
  `Papers.«arxiv-2209.10031».simRU_integral_of_hasLaw_binomial`,
  `Papers.«arxiv-2209.10031».simRU_chebyshev_of_hasLaw_binomial`: reusable Binomial match-count,
  expectation, and Chebyshev bounds for `simRU`.
- `Papers.«arxiv-2209.10031».affineSignature`,
  `Papers.«arxiv-2209.10031».condMatchProb`,
  `Papers.«arxiv-2209.10031».markovFinal_affineSignature_eq`,
  `Papers.«arxiv-2209.10031».matchEvent_affine_prob_eq_general`,
  `Papers.«arxiv-2209.10031».matchEvent_affine_prob_eq`,
  `Papers.«arxiv-2209.10031».matchEvent_affine_prob_eq_of_swap_symm`,
  `Papers.«arxiv-2209.10031».simrum_cond_binomial`,
  `Papers.«arxiv-2209.10031».simrum_prob_eq_averaged_choose`,
  `Papers.«arxiv-2209.10031».simrum_prob_eq_averaged_binomial`,
  `Papers.«arxiv-2209.10031».simRU_abs_sub_le_prob_eq_sum`,
  `Papers.«arxiv-2209.10031».simRU_pow_integral_eq_sum`,
  `Papers.«arxiv-2209.10031».simRU_rpow_integral_eq_sum`,
  `Papers.«arxiv-2209.10031».affine_simRU_abs_sub_le_prob_eq_sum`,
  `Papers.«arxiv-2209.10031».affine_simRU_pow_integral_eq_sum`,
  `Papers.«arxiv-2209.10031».affine_simRU_rpow_integral_eq_sum`.
- `Papers.«arxiv-2209.10031».minHashVal_perm_eq_iff_min_inter_lt_min_symmDiff`,
  `Papers.«arxiv-2209.10031».indepPerm_simRU_prob_eq`,
  `Papers.«arxiv-2209.10031».indepPerm_simRU_tB_prob_eq`,
  `Papers.«arxiv-2209.10031».uniformMeasure_minHashVal_eq_eq_jaccardSim`,
  `Papers.«arxiv-2209.10031».uniformMeasure_minHashVal_gammaSet_eq_eq_jaccardSim`,
  `Papers.«arxiv-2209.10031».uniformMeasure_minHashVal_val_eq_eq_jaccardSim`,
  `Papers.«arxiv-2209.10031».uniformPerm_matchCount_hasLaw_binomial`,
  `Papers.«arxiv-2209.10031».uniformPerm_simRU_prob_eq`,
  `Papers.«arxiv-2209.10031».uniformPerm_simRU_integral`,
  `Papers.«arxiv-2209.10031».uniformPerm_simRU_variance`,
  `Papers.«arxiv-2209.10031».uniformPerm_simRU_chebyshev`,
  `Papers.«arxiv-2209.10031».uniformPerm_simRU_tendstoInDistribution_gaussian`,
  `Papers.«arxiv-2209.10031».uniformPerm_simRU_knownVar_ci_tendsto`,
  `Papers.«arxiv-2209.10031».uniformPerm_simRU_studentized_ci_tendsto`.

## Source correspondence

`main.tex` (Sections 3.IV.B and 3.IV.C):
- Section 3.IV.B: Theorem `theo1` (Eqs. `eq1`, `eq2`, `eq3`), Corollary `cor1` (`SimDev`), and the
  `p`-th moment expansion (`simRU_pow_integral_eq_sum`, `simRU_rpow_integral_eq_sum`).
- Section 3.IV.C: General independent-permutation PMFs (`indepPerm_simRU_prob_eq`,
  `indepPerm_simRU_tB_prob_eq` for `ensembleEstimRum` / `probaEstimRum`) and uniform-permutation
  exact law, moments, Chebyshev bound, CLT, and `1 / √k` confidence intervals.

## Formalization notes

- Eq. (`\label{eq2}`) writes `B(ℓ, ℓ', σ)` against `P(X_α = p, Y_α = q)` while `overlineM`
  swaps `(p, q)` relative to `X_α i + Y_α`; `matchEvent_affine_prob_eq` tracks the swapped pair
  and `matchEvent_affine_prob_eq_of_swap_symm` recovers Eq. (`\label{eq2}`) under swap symmetry.
- Eq. (`\label{eq3}`) omits conditioning on the shared row permutation `σ`; `simrum_cond_binomial`
  and `simrum_prob_eq_averaged_binomial` give the exact conditional and averaged laws.
- `probaEstimRum` omits the complement factor `∏ α ∈ Cᶜ, (1 - P(t(B)))`, restored in
  `indepPerm_simRU_tB_prob_eq`.
- Section 3.IV.C(c) states `#(S₁ ∩ S₂) / n` instead of `jaccardSim S₁ S₂`, omits `sim < 1` in the
  Gaussian standardization, and writes `1 / k` instead of `1 / √k` in the 95% confidence interval.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2209_10031

section Helpers

private lemma measurable_of_countable_dom {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.to_countable (f ⁻¹' s)).measurableSet

private lemma measurableSet_of_countable_dom {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s :=
  (Set.to_countable s).measurableSet

private lemma uniformMeasure_prod_real {n : ℕ} {Ω₂ : Type*} [MeasurableSpace Ω₂]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (ν : Measure Ω₂) [IsProbabilityMeasure ν] {A : Set (Equiv.Perm (Fin n) × Ω₂)}
    (hA : MeasurableSet A) :
    ((Equiv.Perm.uniformMeasure (Fin n)).prod ν).real A =
      ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), ν.real (Prod.mk σ ⁻¹' A) := by
  rw [measureReal_def, Measure.prod_apply hA, lintegral_fintype]
  have hfac : ∀ σ : Equiv.Perm (Fin n), ν (Prod.mk σ ⁻¹' A) *
      Equiv.Perm.uniformMeasure (Fin n) {σ} = ((n.factorial : ℝ≥0∞)⁻¹) * ν (Prod.mk σ ⁻¹' A) :=
    fun σ ↦ by rw [Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin, mul_comm]
  simp_rw [hfac, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun σ _ ↦ measure_ne_top ν _)]; rfl

private lemma sum_powersetCard_bernoulli {k t : ℕ} (p : ℝ) :
    ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
        (∏ _α ∈ C, p) * (∏ _α ∈ Cᶜ, (1 - p)) = (k.choose t : ℝ) * p ^ t * (1 - p) ^ (k - t) := by
  rw [Finset.sum_congr rfl fun C hC ↦ by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hC).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

private lemma simRU_eq_inv_mul_matchCount {k : ℕ} {β : Type*} [DecidableEq β]
    (U₁ U₂ : Fin k → β) :
    simRU U₁ U₂ =
      (k : ℝ)⁻¹ * ((∑ α : Fin k, if U₁ α = U₂ α then (1 : ℕ) else 0 : ℕ) : ℝ) := by
  rw [simRU_def, div_eq_inv_mul, Finset.card_filter]

private lemma measurable_simRU_fun {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {U₁ U₂ : Ω → Fin k → ℕ}
    (hU₁ : Measurable U₁) (hU₂ : Measurable U₂) : Measurable (fun ω ↦ simRU (U₁ ω) (U₂ ω)) := by
  rw [show (fun ω ↦ simRU (U₁ ω) (U₂ ω)) = fun ω ↦
      (k : ℝ)⁻¹ * ((∑ α : Fin k, if U₁ ω α = U₂ ω α then (1 : ℕ) else 0 : ℕ) : ℝ) from
    funext fun ω ↦ simRU_eq_inv_mul_matchCount _ _]
  exact measurable_const.mul (Measurable.of_discrete.comp (Finset.measurable_sum Finset.univ
    fun α _ ↦ (measurable_of_countable_dom (α := ℕ × ℕ) (fun p ↦
      if p.1 = p.2 then (1 : ℕ) else 0)).comp
      (((measurable_pi_apply α).comp hU₁).prodMk ((measurable_pi_apply α).comp hU₂))))

/-- If `k` measurable random variables `X α` are jointly independent and the event `q (X α ω)`
has constant probability `p ∈ [0, 1]`, then the coordinate match count has law `binomial k p`. -/
theorem hasLaw_matchCount_binomial_of_iIndepFun {k : ℕ} {Ω β : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [MeasurableSpace β]
    {X : Fin k → Ω → β} (hX : ∀ α, Measurable (X α)) (hindep : iIndepFun X P)
    (q : β → Prop) [DecidablePred q] (hq : MeasurableSet {b | q b})
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hprob : ∀ α, P.real {ω | q (X α ω)} = p) :
    HasLaw (fun ω ↦ ∑ α : Fin k, if q (X α ω) then (1 : ℕ) else 0)
      (ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩) P := by
  let pI : unitInterval := ⟨p, hp0, hp1⟩
  let g : β → ℕ := fun b ↦ {b | q b}.indicator (1 : β → ℕ) b
  rw [show (fun ω ↦ ∑ α : Fin k, if q (X α ω) then (1 : ℕ) else 0) =
      fun ω ↦ ∑ α : Fin k, g (X α ω) from
    funext fun ω ↦ Finset.sum_congr rfl fun α _ ↦ by simp [g, Set.indicator_apply]]
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli (P := P)
    (hindep.comp (fun _ ↦ g) (fun _ ↦ measurable_const.indicator hq)) (p := pI) fun α ↦ by
    have hind := hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := P)
      ((hX α hq).nullMeasurableSet)
    have hfun : g ∘ X α = (X α ⁻¹' {b | q b}).indicator (1 : Ω → ℕ) :=
      funext fun ω ↦ by simp [g, Set.indicator_apply]
    rw [show (⟨P.real (X α ⁻¹' {b | q b}), measureReal_nonneg, measureReal_le_one⟩ :
      unitInterval) = pI from Subtype.ext (hprob α)] at hind
    exact hfun ▸ hind
  simpa [Fintype.card_fin] using hsum

private lemma simRU_prob_eq_of_hasLaw_binomial {k t : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U₁ U₂ : Ω → Fin k → ℕ) (hk : 0 < k) (p : unitInterval)
    (hlaw : HasLaw (fun ω ↦ ∑ α : Fin k, if U₁ ω α = U₂ ω α then (1 : ℕ) else 0)
      (ProbabilityTheory.binomial k p) P) :
    P.real {ω | simRU (U₁ ω) (U₂ ω) = (t : ℝ) / k} =
      (k.choose t : ℝ) * (p : ℝ) ^ t * (1 - p) ^ (k - t) := by
  have hne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [show {ω | simRU (U₁ ω) (U₂ ω) = (t : ℝ) / k} =
      {ω | (∑ α : Fin k, if U₁ ω α = U₂ ω α then (1 : ℕ) else 0) = t} from by
        ext ω; simp only [Set.mem_ofPred_eq]
        rw [simRU_eq_inv_mul_matchCount, ← div_eq_inv_mul, div_left_inj₀ hne, Nat.cast_inj],
    hlaw.measureReal_eq (p := (· = t)) (measurableSet_singleton t)]
  simpa only [Set.ofPred_eq_eq_singleton] using ProbabilityTheory.binomial_real_singleton k t p

/-- Expectation of `simRU (U₁ ω) (U₂ ω)` when `0 < k` and the coordinate match count has law
`binomial k p`. -/
theorem simRU_integral_of_hasLaw_binomial {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U₁ U₂ : Ω → Fin k → ℕ) (hk : 0 < k) (p : unitInterval)
    (hlaw : HasLaw (fun ω ↦ ∑ α : Fin k, if U₁ ω α = U₂ ω α then (1 : ℕ) else 0)
      (ProbabilityTheory.binomial k p) P) : ∫ ω, simRU (U₁ ω) (U₂ ω) ∂P = (p : ℝ) := by
  have hcast : HasLaw (fun ω ↦ ((∑ α : Fin k, if U₁ ω α = U₂ ω α then (1 : ℕ) else 0 : ℕ) : ℝ))
      Bin(ℝ, k, p) P := HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, rfl⟩ hlaw
  simp_rw [simRU_eq_inv_mul_matchCount, integral_const_mul, integral_of_hasLaw_binomial hcast]
  have hne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; field_simp [hne]

private lemma simRU_variance_of_hasLaw_binomial {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U₁ U₂ : Ω → Fin k → ℕ) (p : unitInterval)
    (hlaw : HasLaw (fun ω ↦ ∑ α : Fin k, if U₁ ω α = U₂ ω α then (1 : ℕ) else 0)
      (ProbabilityTheory.binomial k p) P) :
    Var[fun ω ↦ simRU (U₁ ω) (U₂ ω); P] = (p : ℝ) * (1 - p) / k := by
  have hcast : HasLaw (fun ω ↦ ((∑ α : Fin k, if U₁ ω α = U₂ ω α then (1 : ℕ) else 0 : ℕ) : ℝ))
      Bin(ℝ, k, p) P := HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, rfl⟩ hlaw
  simp_rw [simRU_eq_inv_mul_matchCount, variance_const_mul,
    TauCeti.Probability.variance_of_hasLaw_binomial hcast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; field_simp [hne]

/-- Chebyshev concentration bound for `simRU` when `0 < k` and the coordinate match count follows
`binomial k p`. -/
theorem simRU_chebyshev_of_hasLaw_binomial {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U₁ U₂ : Ω → Fin k → ℕ) (hU₁ : Measurable U₁)
    (hU₂ : Measurable U₂) (hk : 0 < k) (p : unitInterval)
    (hlaw : HasLaw (fun ω ↦ ∑ α : Fin k, if U₁ ω α = U₂ ω α then (1 : ℕ) else 0)
      (ProbabilityTheory.binomial k p) P) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |simRU (U₁ ω) (U₂ ω) - (p : ℝ)|} ≤ (p : ℝ) * (1 - p) / (k * c ^ 2) := by
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (memLp_of_bounded
    (ae_of_all P fun ω ↦ ⟨simRU_nonneg _ _, simRU_le_one _ _⟩)
    (measurable_simRU_fun hU₁ hU₂).aestronglyMeasurable 2) hc
  rw [simRU_integral_of_hasLaw_binomial P U₁ U₂ hk p hlaw,
    simRU_variance_of_hasLaw_binomial P U₁ U₂ p hlaw, div_div] at hcheb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rwa [← measureReal_def, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) (by positivity))] at hreal

end Helpers

section Section3IVB

/-- Random MinHash signature vector of subset `S` under affine mod-`n` hashes. -/
def affineSignature (n k : ℕ) (S : Finset (Fin n))
    (ω : Equiv.Perm (Fin n) × (Fin k → ℕ × ℕ)) : Fin k → ℕ :=
  minHashSignature (fun β i ↦ affineHash1 n (ω.2 β).1 (ω.2 β).2 i) (n + 1) S ω.1

/-- Definitional unfolding lemma for `affineSignature`. -/
theorem affineSignature_def (n k : ℕ) (S : Finset (Fin n))
    (ω : Equiv.Perm (Fin n) × (Fin k → ℕ × ℕ)) :
    affineSignature n k S ω =
      minHashSignature (fun β i ↦ affineHash1 n (ω.2 β).1 (ω.2 β).2 i) (n + 1) S ω.1 := rfl

/-- Coordinate evaluation of `affineSignature` via `minHashVal` and `gammaSet`. -/
@[simp] theorem affineSignature_apply (n k : ℕ) (S : Finset (Fin n))
    (ω : Equiv.Perm (Fin n) × (Fin k → ℕ × ℕ)) (α : Fin k) :
    affineSignature n k S ω α =
      minHashVal (n + 1) (affineHash1 n (ω.2 α).1 (ω.2 α).2) (gammaSet S ω.1) := by
  rw [affineSignature_def, minHashSignature_apply]

private lemma measurable_affineSignature (n k : ℕ) (S : Finset (Fin n))
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    Measurable (affineSignature n k S) := by
  refine measurable_pi_iff.mpr fun α ↦ ?_
  rw [show (fun ω : Equiv.Perm (Fin n) × (Fin k → ℕ × ℕ) ↦ affineSignature n k S ω α) =
      (fun z : Equiv.Perm (Fin n) × (ℕ × ℕ) ↦
        minHashVal (n + 1) (affineHash1 n z.2.1 z.2.2) (gammaSet S z.1)) ∘
      (fun ω ↦ (ω.1, ω.2 α)) from funext fun ω ↦ by simp [affineSignature_apply]]
  exact (measurable_of_countable_dom _).comp
    (measurable_fst.prodMk ((measurable_pi_apply α).comp measurable_snd))

/-- Conditional match probability `p(σ)` for fixed `σ` under pair law `Q`. -/
noncomputable def condMatchProb (n : ℕ) (S₁ S₂ : Finset (Fin n)) (Q : Measure (ℕ × ℕ))
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  Q.real {pq : ℕ × ℕ | overlineM n pq.2 pq.1 σ S₁ = overlineM n pq.2 pq.1 σ S₂}

/-- Definitional unfolding lemma for `condMatchProb`. -/
theorem condMatchProb_def (n : ℕ) (S₁ S₂ : Finset (Fin n)) (Q : Measure (ℕ × ℕ))
    (σ : Equiv.Perm (Fin n)) :
    condMatchProb n S₁ S₂ Q σ =
      Q.real {pq : ℕ × ℕ | overlineM n pq.2 pq.1 σ S₁ = overlineM n pq.2 pq.1 σ S₂} := rfl

/-- `condMatchProb` is always nonnegative. -/
theorem condMatchProb_nonneg (n : ℕ) (S₁ S₂ : Finset (Fin n)) (Q : Measure (ℕ × ℕ))
    (σ : Equiv.Perm (Fin n)) : 0 ≤ condMatchProb n S₁ S₂ Q σ := measureReal_nonneg

/-- `condMatchProb` is at most `1` whenever `Q` is a probability measure. -/
theorem condMatchProb_le_one (n : ℕ) (S₁ S₂ : Finset (Fin n)) (Q : Measure (ℕ × ℕ))
    [IsProbabilityMeasure Q] (σ : Equiv.Perm (Fin n)) : condMatchProb n S₁ S₂ Q σ ≤ 1 :=
  measureReal_le_one

private lemma affineSignature_eq_iff_overlineM (n k : ℕ) (S₁ S₂ : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (xy : Fin k → ℕ × ℕ) (α : Fin k) :
    affineSignature n k S₁ (σ, xy) α = affineSignature n k S₂ (σ, xy) α ↔
      overlineM n (xy α).2 (xy α).1 σ S₁ = overlineM n (xy α).2 (xy α).1 σ S₂ := by
  simp [affineSignature_apply, overlineM_eq_minHashVal_affineHash1]

/-- When `Q` is a.s. supported on `Icc 1 n ×ˢ Icc 1 n`, `condMatchProb` expands over
`BSet n S₁ S₂ σ` with swapped pair `(pq.2, pq.1)`. -/
theorem condMatchProb_eq_sum_BSet (n : ℕ) (S₁ S₂ : Finset (Fin n)) (Q : Measure (ℕ × ℕ))
    [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ pq ∂Q, pq ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n : Set (ℕ × ℕ)))
    (σ : Equiv.Perm (Fin n)) :
    condMatchProb n S₁ S₂ Q σ = ∑ pq ∈ BSet n S₁ S₂ σ, Q.real {(pq.2, pq.1)} := by
  rw [condMatchProb_def]
  let A : Set (ℕ × ℕ) :=
    {pq : ℕ × ℕ | overlineM n pq.2 pq.1 σ S₁ = overlineM n pq.2 pq.1 σ S₂}
  have hAe : A =ᵐ[Q] (A ∩ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n : Set (ℕ × ℕ))) :=
    hQ.mono fun pq hpq ↦ ⟨fun h ↦ ⟨h, hpq⟩, fun h ↦ h.1⟩
  have hinter : (A ∩ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n : Set (ℕ × ℕ))) =
      ((BSet n S₁ S₂ σ).image Prod.swap : Set (ℕ × ℕ)) := by
    ext ⟨x, y⟩; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Finset.mem_coe, Finset.mem_Icc, Finset.mem_image, mem_BSet]
    exact ⟨fun ⟨heq, ⟨hx1, hxn⟩, ⟨hy1, hyn⟩⟩ ↦ ⟨(y, x), ⟨hy1, hyn, hx1, hxn, heq⟩, rfl⟩,
      fun ⟨⟨p, q⟩, ⟨hp1, hpn, hq1, hqn, heq⟩, hswap⟩ ↦ by
        rcases Prod.mk.inj hswap with ⟨rfl, rfl⟩; exact ⟨heq, ⟨hq1, hqn⟩, ⟨hp1, hpn⟩⟩⟩
  rw [measureReal_def, measure_congr hAe, hinter,
    show (↑((BSet n S₁ S₂ σ).image Prod.swap) : Set (ℕ × ℕ)) =
      ⋃ x ∈ (BSet n S₁ S₂ σ).image Prod.swap, ({x} : Set (ℕ × ℕ)) from by ext x; simp,
    measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Q _),
    Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]; simp [measureReal_def, Prod.swap]

/-- For `0 < n`, the iterative signature `markovFinal` on column `h` of `reprMatrix S σ` and
1-based affine hashes equals `affineSignature n k (S h) (σ, xy) α`. -/
theorem markovFinal_affineSignature_eq {n k m : ℕ} (hn : 0 < n) (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (xy : Fin k → ℕ × ℕ) (h : Fin m) (α : Fin k) :
    markovFinal (fun β i ↦ affineHash1 n (xy β).1 (xy β).2 i)
        (fun i ↦ decide (reprMatrix S σ i h = 1)) (n + 1) α =
      affineSignature n k (S h) (σ, xy) α := by
  rw [markovFinal_affineHash1_eq_minHashSignature hn _ _ S σ h α, affineSignature_def]

/-- Exact coordinate-match probability formula without support restrictions on `Q`. -/
theorem matchEvent_affine_prob_eq_general {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q] (α : Fin k) :
    ((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)).real
        {ω | affineSignature n k S₁ ω α = affineSignature n k S₂ ω α} =
      ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), condMatchProb n S₁ S₂ Q σ := by
  have hm : MeasurableSet {ω : Equiv.Perm (Fin n) × (Fin k → ℕ × ℕ) |
      affineSignature n k S₁ ω α = affineSignature n k S₂ ω α} := by
    rw [show {ω : Equiv.Perm (Fin n) × (Fin k → ℕ × ℕ) |
          affineSignature n k S₁ ω α = affineSignature n k S₂ ω α} =
        (fun ω ↦ (ω.1, ω.2 α)) ⁻¹' {z : Equiv.Perm (Fin n) × (ℕ × ℕ) |
          overlineM n z.2.2 z.2.1 z.1 S₁ = overlineM n z.2.2 z.2.1 z.1 S₂} from by
      ext ⟨σ, xy⟩; exact affineSignature_eq_iff_overlineM n k S₁ S₂ σ xy α]
    exact (measurable_fst.prodMk ((measurable_pi_apply α).comp measurable_snd))
      (measurableSet_of_countable_dom _)
  rw [uniformMeasure_prod_real _ hm]; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hpre : Prod.mk σ ⁻¹' {ω | affineSignature n k S₁ ω α = affineSignature n k S₂ ω α} =
      (fun xy : Fin k → ℕ × ℕ ↦ xy α) ⁻¹'
        {pq : ℕ × ℕ | overlineM n pq.2 pq.1 σ S₁ = overlineM n pq.2 pq.1 σ S₂} := by
    ext xy; exact affineSignature_eq_iff_overlineM n k S₁ S₂ σ xy α
  rw [hpre, condMatchProb_def, measureReal_def, measureReal_def,
    (measurePreserving_eval (fun _ : Fin k ↦ Q) α).measure_preimage
      (measurableSet_of_countable_dom _).nullMeasurableSet]

/-- Exact coordinate-match probability of the random affine signature via `BSet`, evaluating `Q` at
swapped pairs `(pq.2, pq.1)` when `Q` is almost surely supported on `Icc 1 n ×ˢ Icc 1 n`. -/
theorem matchEvent_affine_prob_eq {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ pq ∂Q, pq ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n : Set (ℕ × ℕ))) (α : Fin k) :
    ((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)).real
        {ω | affineSignature n k S₁ ω α = affineSignature n k S₂ ω α} =
      ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
        ∑ pq ∈ BSet n S₁ S₂ σ, Q.real {(pq.2, pq.1)} := by
  rw [matchEvent_affine_prob_eq_general]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ condMatchProb_eq_sum_BSet n S₁ S₂ Q hQ σ

/-- Exact coordinate-match probability sum over `BSet` at unswapped pairs `pq` when `Q` is almost
surely supported on `Icc 1 n ×ˢ Icc 1 n` and invariant under coordinate swap. -/
theorem matchEvent_affine_prob_eq_of_swap_symm {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ pq ∂Q, pq ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n : Set (ℕ × ℕ)))
    (hswap : ∀ p q : ℕ, Q.real {(q, p)} = Q.real {(p, q)}) (α : Fin k) :
    ((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)).real
        {ω | affineSignature n k S₁ ω α = affineSignature n k S₂ ω α} =
      ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), ∑ pq ∈ BSet n S₁ S₂ σ, Q.real {pq} := by
  rw [matchEvent_affine_prob_eq S₁ S₂ Q hQ α]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun pq _ ↦ hswap pq.1 pq.2

/-- Conditional Binomial law for fixed row permutation `σ`. -/
theorem simrum_cond_binomial {n k : ℕ} (S₁ S₂ : Finset (Fin n)) (Q : Measure (ℕ × ℕ))
    [IsProbabilityMeasure Q] (σ : Equiv.Perm (Fin n)) :
    HasLaw
      (fun xy : Fin k → ℕ × ℕ ↦
        ∑ α : Fin k,
          if affineSignature n k S₁ (σ, xy) α = affineSignature n k S₂ (σ, xy) α then 1 else 0)
      (ProbabilityTheory.binomial k
        ⟨condMatchProb n S₁ S₂ Q σ, condMatchProb_nonneg n S₁ S₂ Q σ,
          condMatchProb_le_one n S₁ S₂ Q σ⟩)
      (Measure.pi fun _ : Fin k ↦ Q) := by
  let q : ℕ × ℕ → Prop := fun pq ↦ overlineM n pq.2 pq.1 σ S₁ = overlineM n pq.2 pq.1 σ S₂
  rw [show (fun xy : Fin k → ℕ × ℕ ↦ ∑ α : Fin k,
        if affineSignature n k S₁ (σ, xy) α = affineSignature n k S₂ (σ, xy) α then 1 else 0) =
      fun xy : Fin k → ℕ × ℕ ↦ ∑ α : Fin k, if q (xy α) then 1 else 0 from
    funext fun xy ↦ Finset.sum_congr rfl fun α _ ↦ by simp [q, overlineM_eq_minHashVal_affineHash1]]
  refine hasLaw_matchCount_binomial_of_iIndepFun (Measure.pi fun _ : Fin k ↦ Q)
    (fun α ↦ measurable_pi_apply α) (iIndepFun_pi fun _ ↦ aemeasurable_id) q
    (measurableSet_of_countable_dom _) (condMatchProb_nonneg n S₁ S₂ Q σ)
    (condMatchProb_le_one n S₁ S₂ Q σ) fun α ↦ ?_
  have hmp := (measurePreserving_eval (fun _ : Fin k ↦ Q) α).measure_preimage
    (s := {pq | q pq}) (measurableSet_of_countable_dom _).nullMeasurableSet
  rw [condMatchProb_def, measureReal_def, measureReal_def, ← hmp]; rfl

/-- Exact point probability `P(simRU = t / k)` (`0 < k`) for the random affine signature,
expressed as the uniform average over `σ : Equiv.Perm (Fin n)` of Binomial mass with parameter
`condMatchProb n S₁ S₂ Q σ`. -/
theorem simrum_prob_eq_averaged_choose {n k t : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hk : 0 < k) (S₁ S₂ : Finset (Fin n))
    (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q] :
    ((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)).real
        {ω | simRU (affineSignature n k S₁ ω) (affineSignature n k S₂ ω) = (t : ℝ) / k} =
      ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
        (k.choose t : ℝ) * condMatchProb n S₁ S₂ Q σ ^ t *
          (1 - condMatchProb n S₁ S₂ Q σ) ^ (k - t) := by
  have hm : MeasurableSet
      {ω | simRU (affineSignature n k S₁ ω) (affineSignature n k S₂ ω) = (t : ℝ) / k} :=
    (measurable_simRU_fun (measurable_affineSignature n k S₁)
      (measurable_affineSignature n k S₂)) (measurableSet_singleton _)
  rw [uniformMeasure_prod_real _ hm]; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact simRU_prob_eq_of_hasLaw_binomial (Measure.pi fun _ : Fin k ↦ Q) _ _ hk
    ⟨condMatchProb n S₁ S₂ Q σ, condMatchProb_nonneg n S₁ S₂ Q σ,
      condMatchProb_le_one n S₁ S₂ Q σ⟩ (simrum_cond_binomial S₁ S₂ Q σ)

/-- Exact point probability `P(simRU = t / k)` (`0 < k`) for the random affine signature,
expressed as the uniform average over `σ` of sums over `t`-element subsets `C ⊆ Fin k` of
Bernoulli products. -/
theorem simrum_prob_eq_averaged_binomial {n k t : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hk : 0 < k) (S₁ S₂ : Finset (Fin n))
    (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q] :
    ((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)).real
        {ω | simRU (affineSignature n k S₁ ω) (affineSignature n k S₂ ω) = (t : ℝ) / k} =
      ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
        ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
          (∏ _α ∈ C, condMatchProb n S₁ S₂ Q σ) *
            (∏ _α ∈ Cᶜ, (1 - condMatchProb n S₁ S₂ Q σ)) := by
  rw [simrum_prob_eq_averaged_choose hk S₁ S₂ Q]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦
    (sum_powersetCard_bernoulli (condMatchProb n S₁ S₂ Q σ)).symm

/-- Grid-sum formula for `P.real {ω | |simRU (U₁ ω) (U₂ ω) - p₀| ≤ ε}` when `0 < k` and `U₁`,
`U₂` are measurable signatures. -/
theorem simRU_abs_sub_le_prob_eq_sum {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U₁ U₂ : Ω → Fin k → ℕ} (hU₁ : Measurable U₁) (hU₂ : Measurable U₂)
    (hk : 0 < k) (p₀ ε : ℝ) :
    P.real {ω | |simRU (U₁ ω) (U₂ ω) - p₀| ≤ ε} =
      ∑ t ∈ (Finset.range (k + 1)).filter
          (fun t : ℕ ↦ (k : ℝ) * (p₀ - ε) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (k : ℝ) * (p₀ + ε)),
        P.real {ω | simRU (U₁ ω) (U₂ ω) = (t : ℝ) / k} := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let F : Finset ℕ := (Finset.range (k + 1)).filter
    (fun t : ℕ ↦ (k : ℝ) * (p₀ - ε) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (k : ℝ) * (p₀ + ε))
  have hset : {ω | |simRU (U₁ ω) (U₂ ω) - p₀| ≤ ε} =
      ⋃ t ∈ F, {ω | simRU (U₁ ω) (U₂ ω) = (t : ℝ) / k} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, F, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun hle ↦ ?_, fun ⟨t, ⟨_, hlo, hhi⟩, heq⟩ ↦ ?_⟩
    · obtain ⟨t, ht, heq⟩ := simRU_mem_grid (U₁ ω) (U₂ ω); rw [heq, abs_sub_le_iff] at hle
      have h1 : (p₀ - ε) * k ≤ t := (le_div_iff₀ hkpos).mp (sub_le_comm.mp hle.2)
      have h2 : (t : ℝ) ≤ (p₀ + ε) * k := (div_le_iff₀ hkpos).mp (sub_le_iff_le_add'.mp hle.1)
      exact ⟨t, ⟨ht, by linarith, by linarith⟩, heq⟩
    · have hlo' : p₀ - ε ≤ (t : ℝ) / k := (le_div_iff₀ hkpos).mpr (by linarith)
      have hhi' : (t : ℝ) / k ≤ p₀ + ε := (div_le_iff₀ hkpos).mpr (by linarith)
      rw [heq, abs_sub_le_iff]; exact ⟨sub_le_iff_le_add'.mpr hhi', sub_le_comm.mpr hlo'⟩
  have hdisj : (F : Set ℕ).PairwiseDisjoint (fun t ↦ {ω | simRU (U₁ ω) (U₂ ω) = (t : ℝ) / k}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hne (Nat.cast_injective ((div_left_inj₀ hkpos.ne').mp (h1.symm.trans h2)))
  rw [hset, measureReal_def, measure_biUnion_finset hdisj
    (fun _ _ ↦ (measurable_simRU_fun hU₁ hU₂) (measurableSet_singleton _)),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]; rfl

private lemma simRU_comp_integral_eq_sum {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U₁ U₂ : Ω → Fin k → ℕ} (hU₁ : Measurable U₁) (hU₂ : Measurable U₂)
    (f : ℝ → ℝ) :
    ∫ ω, f (simRU (U₁ ω) (U₂ ω)) ∂P =
      ∑ t ∈ Finset.range (k + 1),
        f ((t : ℝ) / k) * P.real {ω | simRU (U₁ ω) (U₂ ω) = (t : ℝ) / k} := by
  let E : ℕ → Set Ω := fun t ↦ {ω | simRU (U₁ ω) (U₂ ω) = (t : ℝ) / k}
  have hEm : ∀ t, MeasurableSet (E t) := fun t ↦
    (measurable_simRU_fun hU₁ hU₂) (measurableSet_singleton _)
  have hdisj : ∀ t₁ ∈ Finset.range (k + 1), ∀ t₂ ∈ Finset.range (k + 1),
      t₁ ≠ t₂ → Disjoint (E t₁) (E t₂) := fun t₁ ht₁ t₂ ht₂ hne ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_add, Finset.range_one, Finset.mem_singleton] at ht₁ ht₂
      exact absurd (ht₁.trans ht₂.symm) hne
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (Nat.cast_injective ((div_left_inj₀ (Nat.cast_pos.mpr hk).ne').mp (h1.symm.trans h2)))
  have hdecom : (fun ω ↦ f (simRU (U₁ ω) (U₂ ω))) =
      fun ω ↦ ∑ t ∈ Finset.range (k + 1), (E t).indicator (fun _ ↦ f ((t : ℝ) / k)) ω := by
    funext ω; obtain ⟨t₀, ht₀, heq⟩ := simRU_mem_grid (U₁ ω) (U₂ ω)
    have ht₀mem : t₀ ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht₀)
    rw [Finset.sum_eq_single t₀ (fun t ht hne ↦ by
      simp [show ω ∉ E t from fun hm ↦ (Set.disjoint_left.mp (hdisj t ht t₀ ht₀mem hne)) hm heq])
      (fun hnot ↦ absurd ht₀mem hnot)]; simp [E, heq]
  rw [hdecom, integral_finsetSum (Finset.range (k + 1))
    fun t _ ↦ (integrable_const (f ((t : ℝ) / k))).indicator (hEm t)]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [integral_indicator_const (f ((t : ℝ) / k)) (hEm t), smul_eq_mul, mul_comm]

/-- Natural-power moment `∫ ω, (simRU (U₁ ω) (U₂ ω)) ^ r ∂P` expressed as a discrete sum over
`{t / k | t ≤ k}` for measurable signatures `U₁` and `U₂`. -/
theorem simRU_pow_integral_eq_sum {k r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U₁ U₂ : Ω → Fin k → ℕ} (hU₁ : Measurable U₁) (hU₂ : Measurable U₂) :
    ∫ ω, (simRU (U₁ ω) (U₂ ω)) ^ r ∂P =
      ∑ t ∈ Finset.range (k + 1),
        ((t : ℝ) / k) ^ r * P.real {ω | simRU (U₁ ω) (U₂ ω) = (t : ℝ) / k} :=
  simRU_comp_integral_eq_sum hU₁ hU₂ (· ^ r)

/-- Real-exponent moment `∫ ω, (simRU (U₁ ω) (U₂ ω)) ^ p ∂P` for any `p : ℝ` expressed as a
discrete sum over `{t / k | t ≤ k}` for measurable signatures `U₁` and `U₂`. -/
theorem simRU_rpow_integral_eq_sum {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U₁ U₂ : Ω → Fin k → ℕ} (hU₁ : Measurable U₁) (hU₂ : Measurable U₂)
    (p : ℝ) :
    ∫ ω, (simRU (U₁ ω) (U₂ ω)) ^ p ∂P =
      ∑ t ∈ Finset.range (k + 1),
        ((t : ℝ) / k) ^ p * P.real {ω | simRU (U₁ ω) (U₂ ω) = (t : ℝ) / k} :=
  simRU_comp_integral_eq_sum hU₁ hU₂ (· ^ p)

/-- Deviation-band probability `P.real {ω | |simRU - p₀| ≤ ε}` (`0 < k`) for the random affine
MinHash signature, expressed as a sum over grid points `t ≤ k`. -/
theorem affine_simRU_abs_sub_le_prob_eq_sum {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hk : 0 < k) (S₁ S₂ : Finset (Fin n))
    (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q] (p₀ ε : ℝ) :
    ((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)).real
        {ω | |simRU (affineSignature n k S₁ ω) (affineSignature n k S₂ ω) - p₀| ≤ ε} =
      ∑ t ∈ (Finset.range (k + 1)).filter
          (fun t : ℕ ↦ (k : ℝ) * (p₀ - ε) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (k : ℝ) * (p₀ + ε)),
        ((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)).real
          {ω | simRU (affineSignature n k S₁ ω) (affineSignature n k S₂ ω) = (t : ℝ) / k} :=
  simRU_abs_sub_le_prob_eq_sum (measurable_affineSignature n k S₁)
    (measurable_affineSignature n k S₂) hk p₀ ε

/-- Natural-power moment of `simRU` for the random affine MinHash signature, expressed as a sum
over `{t / k | t ≤ k}`. -/
theorem affine_simRU_pow_integral_eq_sum {n k r : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q] :
    ∫ ω, (simRU (affineSignature n k S₁ ω) (affineSignature n k S₂ ω)) ^ r
        ∂((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)) =
      ∑ t ∈ Finset.range (k + 1),
        ((t : ℝ) / k) ^ r *
          ((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)).real
            {ω | simRU (affineSignature n k S₁ ω) (affineSignature n k S₂ ω) = (t : ℝ) / k} :=
  simRU_pow_integral_eq_sum (measurable_affineSignature n k S₁) (measurable_affineSignature n k S₂)

/-- Real-exponent moment of `simRU` for any `p : ℝ` under the random affine MinHash signature,
expressed as a sum over `{t / k | t ≤ k}`. -/
theorem affine_simRU_rpow_integral_eq_sum {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q] (p : ℝ) :
    ∫ ω, (simRU (affineSignature n k S₁ ω) (affineSignature n k S₂ ω)) ^ p
        ∂((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)) =
      ∑ t ∈ Finset.range (k + 1),
        ((t : ℝ) / k) ^ p *
          ((Equiv.Perm.uniformMeasure (Fin n)).prod (Measure.pi fun _ : Fin k ↦ Q)).real
            {ω | simRU (affineSignature n k S₁ ω) (affineSignature n k S₂ ω) = (t : ℝ) / k} :=
  simRU_rpow_integral_eq_sum (measurable_affineSignature n k S₁)
    (measurable_affineSignature n k S₂) p

end Section3IVB

section Section3IVC

/-- For a permutation `τ : Equiv.Perm (Fin n)` and `(S₁ ∪ S₂).Nonempty`, the 1-based MinHash
values of `S₁` and `S₂` agree iff the minimum over `S₁ ∩ S₂` is strictly less than the minimum over
`(S₁ \ S₂) ∪ (S₂ \ S₁)`. -/
theorem minHashVal_perm_eq_iff_min_inter_lt_min_symmDiff {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) (τ : Equiv.Perm (Fin n)) :
    minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
        minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂ ↔
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) (S₁ ∩ S₂) <
        minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) ((S₁ \ S₂) ∪ (S₂ \ S₁)) := by
  simpa only [gammaSet_one] using minHashVal_eq_iff_min_inter_lt_min_symmDiff (n + 1)
    (fun i ↦ (τ i).1 + 1) S₁ S₂ 1 hne (fun i _ ↦ Nat.succ_lt_succ (τ i).isLt)
    (fun i _ j _ hij ↦ τ.injective (Fin.ext (Nat.succ.inj hij)))

/-- Exact probability mass function of `simRU` at `t / k` (`0 < k`) under independent (not
necessarily identically distributed) measurable random permutations
`Z : Fin k → Ω → Equiv.Perm (Fin n)`, summed over `t`-element subsets `C : Finset (Fin k)`. -/
theorem indepPerm_simRU_prob_eq {n k t : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Fin k → Ω → Equiv.Perm (Fin n)}
    (hZm : ∀ α, Measurable (Z α)) (hindep : iIndepFun Z P) (hk : 0 < k)
    (S₁ S₂ : Finset (Fin n)) :
    P.real {ω | simRU (fun α ↦ minHashVal (n + 1) (fun i ↦ (Z α ω i).1 + 1) S₁)
        (fun α ↦ minHashVal (n + 1) (fun i ↦ (Z α ω i).1 + 1) S₂) = (t : ℝ) / k} =
      ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
        (∏ α ∈ C, (P.map (Z α)).real
          {τ : Equiv.Perm (Fin n) |
            minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
              minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂}) *
        (∏ α ∈ Cᶜ, (P.map (Z α)).real
          {τ : Equiv.Perm (Fin n) |
            minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ ≠
              minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂}) := by
  let B : Set (Equiv.Perm (Fin n)) :=
    {τ | minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂}
  let E : Finset (Fin k) → Set Ω :=
    fun C ↦ ⋂ α ∈ (Finset.univ : Finset (Fin k)), Z α ⁻¹' (if α ∈ C then B else Bᶜ)
  have hBm : MeasurableSet B := measurableSet_of_countable_dom B
  have hEm : ∀ C : Finset (Fin k), MeasurableSet (E C) := fun C ↦
    MeasurableSet.biInter (Set.to_countable _) fun α _ ↦
      hZm α (by split_ifs <;> [exact hBm; exact hBm.compl])
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hset : {ω | simRU (fun α ↦ minHashVal (n + 1) (fun i ↦ (Z α ω i).1 + 1) S₁)
      (fun α ↦ minHashVal (n + 1) (fun i ↦ (Z α ω i).1 + 1) S₂) = (t : ℝ) / k} =
      ⋃ C ∈ (Finset.univ : Finset (Fin k)).powersetCard t, E C := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, simRU_def, div_left_inj₀ hkpos.ne', Nat.cast_inj]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter fun α : Fin k ↦ Z α ω ∈ B, hcard, ?_⟩
      simp only [E, Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage]
      intro α; by_cases hα : Z α ω ∈ B <;> simp [hα]
    · rintro ⟨C, hC, hmem⟩
      have hfilt : (Finset.univ.filter fun α : Fin k ↦
          minHashVal (n + 1) (fun i ↦ (Z α ω i).1 + 1) S₁ =
            minHashVal (n + 1) (fun i ↦ (Z α ω i).1 + 1) S₂) = C := by
        ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmα := Set.mem_iInter₂.mp hmem α (Finset.mem_univ α)
        simp only [Set.mem_preimage] at hmα
        by_cases hα : α ∈ C <;> simp_all [B]
      rw [hfilt, hC]
  have hdisj :
      ((Finset.univ : Finset (Fin k)).powersetCard t : Set (Finset (Fin k))).PairwiseDisjoint
        E := by
    intro C₁ _ C₂ _ hne; change Disjoint (E C₁) (E C₂); rw [Set.disjoint_left]
    intro ω h1 h2; apply hne
    ext α
    have hm1 := Set.mem_iInter₂.mp h1 α (Finset.mem_univ α)
    have hm2 := Set.mem_iInter₂.mp h2 α (Finset.mem_univ α)
    simp only [Set.mem_preimage] at hm1 hm2
    by_cases hα1 : α ∈ C₁ <;> by_cases hα2 : α ∈ C₂ <;> simp_all
  rw [hset, measureReal_def, measure_biUnion_finset hdisj (fun C _ ↦ hEm C),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  dsimp only [E]
  rw [hindep.measure_inter_preimage_eq_mul Finset.univ
    (fun α _ ↦ by split_ifs <;> [exact hBm; exact hBm.compl]),
    ENNReal.toReal_prod, ← Finset.prod_mul_prod_compl C]
  congr 1
  · refine Finset.prod_congr rfl fun α hα ↦ ?_
    rw [ite_eq_left hα, measureReal_def, Measure.map_apply (hZm α) hBm]
  · refine Finset.prod_congr rfl fun α hα ↦ ?_
    have hα' : α ∉ C := Finset.mem_compl.mp hα
    change (P (Z α ⁻¹' if α ∈ C then B else Bᶜ)).toReal = (P.map (Z α)).real Bᶜ
    rw [ite_eq_right hα', measureReal_def, Measure.map_apply (hZm α) hBm.compl]

/-- Exact probability mass function of `simRU` at `t / k` (`0 < k`, `(S₁ ∪ S₂).Nonempty`) for
independent measurable permutations `Z`, expressed via the minimum-comparison event on `S₁ ∩ S₂`
versus `(S₁ \ S₂) ∪ (S₂ \ S₁)` and including the `Cᶜ` complement product. -/
theorem indepPerm_simRU_tB_prob_eq {n k t : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Fin k → Ω → Equiv.Perm (Fin n)}
    (hZm : ∀ α, Measurable (Z α)) (hindep : iIndepFun Z P) (hk : 0 < k)
    (S₁ S₂ : Finset (Fin n)) (hne : (S₁ ∪ S₂).Nonempty) :
    P.real {ω | simRU (fun α ↦ minHashVal (n + 1) (fun i ↦ (Z α ω i).1 + 1) S₁)
        (fun α ↦ minHashVal (n + 1) (fun i ↦ (Z α ω i).1 + 1) S₂) = (t : ℝ) / k} =
      ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
        (∏ α ∈ C, (P.map (Z α)).real
          {τ : Equiv.Perm (Fin n) |
            minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) (S₁ ∩ S₂) <
              minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) ((S₁ \ S₂) ∪ (S₂ \ S₁))}) *
        (∏ α ∈ Cᶜ, (1 - (P.map (Z α)).real
          {τ : Equiv.Perm (Fin n) |
            minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) (S₁ ∩ S₂) <
              minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) ((S₁ \ S₂) ∪ (S₂ \ S₁))})) := by
  let B : Set (Equiv.Perm (Fin n)) :=
    {τ | minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂}
  let tB : Set (Equiv.Perm (Fin n)) :=
    {τ | minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) (S₁ ∩ S₂) <
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) ((S₁ \ S₂) ∪ (S₂ \ S₁))}
  have hBtB : B = tB := by
    ext τ; exact minHashVal_perm_eq_iff_min_inter_lt_min_symmDiff S₁ S₂ hne τ
  rw [indepPerm_simRU_prob_eq P hZm hindep hk S₁ S₂]
  refine Finset.sum_congr rfl fun C _ ↦ congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun α _ ↦ by
      change (P.map (Z α)).real B = (P.map (Z α)).real tB
      rw [hBtB])
    (Finset.prod_congr rfl fun α _ ↦ by
      have _ : IsProbabilityMeasure (P.map (Z α)) :=
        (Measure.isProbabilityMeasure_map_iff (hZm α).aemeasurable).2 inferInstance
      change (P.map (Z α)).real Bᶜ = 1 - (P.map (Z α)).real tB
      rw [probReal_compl_eq_one_sub (measurableSet_of_countable_dom B), hBtB])

private lemma swap_mem_finset_iff {α : Type*} [DecidableEq α] {U : Finset α} {a b : α}
    (ha : a ∈ U) (hb : b ∈ U) (i : α) : Equiv.swap a b i ∈ U ↔ i ∈ U := by
  by_cases hia : i = a
  · subst hia; simp [hb, ha]
  · by_cases hib : i = b
    · subst hib; simp [ha, hb]
    · simp [Equiv.swap_apply_of_ne_of_ne hia hib]

private lemma minHashVal_eq_of_le_all {n topVal : ℕ} {f : Fin n → ℕ} {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ S) (hle : ∀ i ∈ S, f x ≤ f i) : minHashVal topVal f S = f x :=
  le_antisymm (minHashVal_le_of_mem topVal f hx)
    (let ⟨y, hy, heq⟩ := exists_mem_eq_minHashVal topVal f ⟨x, hx⟩; heq ▸ hle y hy)

private lemma minHashVal_perm_eq_mem_other {n : ℕ} (τ : Equiv.Perm (Fin n))
    {A B : Finset (Fin n)} {x : Fin n} (hxA : x ∈ A)
    (hleA : ∀ i ∈ A, (τ x).1 + 1 ≤ (τ i).1 + 1)
    (hval : minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) A =
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) B) : x ∈ B := by
  have hmB : minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) B = (τ x).1 + 1 :=
    hval.symm.trans (minHashVal_eq_of_le_all hxA hleA)
  have hneB : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hE ↦ by
    rw [hE, minHashVal_empty] at hmB; have := Nat.succ_lt_succ (τ x).isLt; omega
  obtain ⟨y, hy, hy_eq⟩ := exists_mem_eq_minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) hneB
  rw [hmB] at hy_eq; exact (τ.injective (Fin.ext (Nat.succ.inj hy_eq))) ▸ hy

/-- Under `Equiv.Perm.uniformMeasure (Fin n)` and `(S₁ ∪ S₂).Nonempty`, the probability that two
sets have equal 1-based `minHashVal` equals `jaccardSim S₁ S₂`. -/
theorem uniformMeasure_minHashVal_eq_eq_jaccardSim {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {τ : Equiv.Perm (Fin n) |
          minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
            minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂} =
      jaccardSim S₁ S₂ := by
  let U := S₁ ∪ S₂
  let argminU : Equiv.Perm (Fin n) → Fin n := fun τ ↦ τ.symm ((U.image τ).min' (hne.image τ))
  have hmemU : ∀ τ : Equiv.Perm (Fin n), argminU τ ∈ U := fun τ ↦ by
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image τ))
    dsimp only [argminU]; rw [← heq, τ.symm_apply_apply]; exact hy
  have hleU : ∀ (τ : Equiv.Perm (Fin n)) (i : Fin n), i ∈ U → τ (argminU τ) ≤ τ i :=
    fun τ i hi ↦ by dsimp only [argminU]; rw [τ.apply_symm_apply]; exact
      Finset.min'_le _ _ (Finset.mem_image_of_mem τ hi)
  have hswap_arg : ∀ {a b : Fin n}, a ∈ U → b ∈ U → ∀ τ : Equiv.Perm (Fin n),
      argminU (τ * Equiv.swap a b) = Equiv.swap a b (argminU τ) := fun {a b} ha hb τ ↦ by
    have himg : U.image (τ * Equiv.swap a b) = U.image τ := by
      ext y; simp only [Finset.mem_image, Equiv.Perm.mul_apply]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨Equiv.swap a b i, (swap_mem_finset_iff ha hb i).mpr hi, heq⟩,
        fun ⟨j, hj, heq⟩ ↦ ⟨Equiv.swap a b j, (swap_mem_finset_iff ha hb j).mpr hj, by simp [heq]⟩⟩
    dsimp only [argminU]
    have hmin : (U.image (τ * Equiv.swap a b)).min' (hne.image (τ * Equiv.swap a b)) =
        (U.image τ).min' (hne.image τ) := by simp_rw [himg]
    rw [hmin, Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
  have heq_iff : ∀ τ : Equiv.Perm (Fin n), (minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂) ↔ argminU τ ∈ S₁ ∩ S₂ := fun τ ↦
    ⟨fun hval ↦ by
      rcases Finset.mem_union.mp (hmemU τ) with hx₁ | hx₂
      · exact Finset.mem_inter.mpr ⟨hx₁, minHashVal_perm_eq_mem_other τ hx₁
          (fun i hi ↦ Nat.succ_le_succ (hleU τ i (Finset.mem_union_left S₂ hi))) hval⟩
      · exact Finset.mem_inter.mpr ⟨minHashVal_perm_eq_mem_other τ hx₂
          (fun i hi ↦ Nat.succ_le_succ (hleU τ i (Finset.mem_union_right S₁ hi))) hval.symm, hx₂⟩,
     fun hx ↦ by
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
      rw [minHashVal_eq_of_le_all (f := fun i ↦ (τ i).1 + 1) hx₁
            (fun i hi ↦ Nat.succ_le_succ (hleU τ i (Finset.mem_union_left S₂ hi))),
          minHashVal_eq_of_le_all (f := fun i ↦ (τ i).1 + 1) hx₂
            (fun i hi ↦ Nat.succ_le_succ (hleU τ i (Finset.mem_union_right S₁ hi)))]⟩
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  have hconst_prob : ∀ a ∈ U, ∀ b ∈ U, μ.real {τ : Equiv.Perm (Fin n) | argminU τ = a} =
      μ.real {τ : Equiv.Perm (Fin n) | argminU τ = b} := fun a ha b hb ↦ by
    have hpre : (· * Equiv.swap a b) ⁻¹' {τ : Equiv.Perm (Fin n) | argminU τ = a} =
        {τ : Equiv.Perm (Fin n) | argminU τ = b} := by
      ext τ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hswap_arg ha hb τ]
      exact ⟨fun h ↦ by simpa using congrArg (Equiv.swap a b) h, fun h ↦ by rw [h]; simp⟩
    dsimp only [μ]; rw [measureReal_def, measureReal_def]
    conv_lhs => rw [← Equiv.Perm.map_mulRight_uniformMeasure (Equiv.swap a b),
      Measure.map_apply (measurable_of_countable_dom _) (measurableSet_of_countable_dom _), hpre]
  obtain ⟨a₀, ha₀⟩ := hne
  have hdisj : ∀ a b : Fin n, a ≠ b → Disjoint {τ : Equiv.Perm (Fin n) | argminU τ = a}
      {τ : Equiv.Perm (Fin n) | argminU τ = b} :=
    fun _ _ hab ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hab (h1.symm.trans h2)
  have hval_p : μ.real {τ : Equiv.Perm (Fin n) | argminU τ = a₀} = (#U : ℝ)⁻¹ := by
    have huniv : μ (⋃ a ∈ U, {τ : Equiv.Perm (Fin n) | argminU τ = a}) = 1 := by
      rw [show (⋃ a ∈ U, {τ : Equiv.Perm (Fin n) | argminU τ = a}) = Set.univ from by
        ext τ; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, exists_prop]
        exact ⟨argminU τ, hmemU τ, rfl⟩, measure_univ]
    rw [measure_biUnion_finset (fun a _ b _ hab ↦ hdisj a b hab)
      (fun _ _ ↦ measurableSet_of_countable_dom _)] at huniv
    have hr := congrArg ENNReal.toReal huniv
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), ENNReal.toReal_one,
      Finset.sum_congr rfl fun a ha ↦ by rw [← measureReal_def, hconst_prob a ha a₀ ha₀],
      Finset.sum_const, nsmul_eq_mul] at hr
    have hUpos : (#U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a₀, ha₀⟩).ne'
    rw [← one_div, eq_div_iff hUpos, mul_comm]; exact hr
  rw [show {τ : Equiv.Perm (Fin n) | minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
          minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂} =
      ⋃ a ∈ S₁ ∩ S₂, {τ : Equiv.Perm (Fin n) | argminU τ = a} from by
        ext τ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, heq_iff]
        exact ⟨fun hx ↦ ⟨argminU τ, hx, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩,
    measureReal_def, measure_biUnion_finset (fun a _ b _ hab ↦ hdisj a b hab)
      (fun _ _ ↦ measurableSet_of_countable_dom _),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _),
    Finset.sum_congr rfl fun a ha ↦ by rw [← measureReal_def,
      hconst_prob a (Finset.mem_union_left S₂ (Finset.mem_inter.mp ha).1) a₀ ha₀, hval_p],
    Finset.sum_const, nsmul_eq_mul, jaccardSim_def, div_eq_mul_inv]

/-- Row-permutation `gammaSet` counterpart of `uniformMeasure_minHashVal_eq_eq_jaccardSim`. -/
theorem uniformMeasure_minHashVal_gammaSet_eq_eq_jaccardSim {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (S₁ S₂ : Finset (Fin n)) (hne : (S₁ ∪ S₂).Nonempty) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {τ : Equiv.Perm (Fin n) | minHashVal (n + 1) (fun i ↦ i.1 + 1) (gammaSet S₁ τ) =
          minHashVal (n + 1) (fun i ↦ i.1 + 1) (gammaSet S₂ τ)} = jaccardSim S₁ S₂ := by
  have hbridge : ∀ (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
      minHashVal (n + 1) (fun i ↦ i.1 + 1) (gammaSet S τ) =
        minHashVal (n + 1) (fun i ↦ (τ⁻¹ i).1 + 1) S := fun S τ ↦ by
    by_cases hS : S.Nonempty
    · refine le_antisymm ?_ ?_
      · obtain ⟨_, hi, heq⟩ := exists_mem_eq_minHashVal (n + 1) (fun i ↦ (τ⁻¹ i).1 + 1) hS
        exact heq ▸ minHashVal_le_of_mem (n + 1) (fun j ↦ j.1 + 1)
          ((mem_gammaSet _ _ _).mpr (by simpa using hi))
      · obtain ⟨_, hj, heq⟩ :=
          exists_mem_eq_minHashVal (n + 1) (fun i ↦ i.1 + 1) ((gammaSet_nonempty_iff S τ).mpr hS)
        rw [← heq]; simpa using minHashVal_le_of_mem (n + 1) (fun i ↦ (τ⁻¹ i).1 + 1)
          ((mem_gammaSet _ _ _).mp hj)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, gammaSet_empty,
        minHashVal_empty, minHashVal_empty]
  simp_rw [hbridge]
  rw [← show (fun τ : Equiv.Perm (Fin n) ↦ τ⁻¹) ⁻¹'
      {τ : Equiv.Perm (Fin n) | minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
          minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂} =
      {τ : Equiv.Perm (Fin n) | minHashVal (n + 1) (fun i ↦ (τ⁻¹ i).1 + 1) S₁ =
          minHashVal (n + 1) (fun i ↦ (τ⁻¹ i).1 + 1) S₂} from rfl, measureReal_def]
  conv_lhs => rw [← Equiv.Perm.map_inv_uniformMeasure (α := Fin n)]
  rw [Measure.map_apply (measurable_of_countable_dom _) (measurableSet_of_countable_dom _),
    ← measureReal_def]; exact uniformMeasure_minHashVal_eq_eq_jaccardSim S₁ S₂ hne

/-- `0`-based `Fin.val` variant of `uniformMeasure_minHashVal_eq_eq_jaccardSim`. -/
theorem uniformMeasure_minHashVal_val_eq_eq_jaccardSim {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (S₁ S₂ : Finset (Fin n)) (hne : (S₁ ∪ S₂).Nonempty) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {τ : Equiv.Perm (Fin n) | minHashVal (n + 1) (fun i ↦ (τ i).1) S₁ =
          minHashVal (n + 1) (fun i ↦ (τ i).1) S₂} = jaccardSim S₁ S₂ := by
  have heq : ∀ τ : Equiv.Perm (Fin n),
      (minHashVal (n + 1) (fun i ↦ (τ i).1) S₁ = minHashVal (n + 1) (fun i ↦ (τ i).1) S₂) ↔
        (minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
          minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂) := fun τ ↦ by
    have hshift : ∀ S : Finset (Fin n), S.Nonempty →
        minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S =
          minHashVal (n + 1) (fun i ↦ (τ i).1) S + 1 := fun S hS ↦ le_antisymm
      (let ⟨_, hi, h⟩ := exists_mem_eq_minHashVal (n + 1) (fun i ↦ (τ i).1) hS
       h ▸ minHashVal_le_of_mem (n + 1) (fun i ↦ (τ i).1 + 1) hi)
      (let ⟨_, hi, _⟩ := exists_mem_eq_minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) hS
       by have := minHashVal_le_of_mem (n + 1) (fun i ↦ (τ i).1) hi; omega)
    have hlt_b : ∀ S : Finset (Fin n), S.Nonempty →
        minHashVal (n + 1) (fun i ↦ (τ i).1) S < n + 1 ∧
          minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S < n + 1 := fun S ⟨i, hi⟩ ↦
      ⟨(minHashVal_le_of_mem (n + 1) (fun j ↦ (τ j).1) hi).trans_lt (Nat.lt_succ_of_lt (τ i).isLt),
       (minHashVal_le_of_mem (n + 1) (fun j ↦ (τ j).1 + 1) hi).trans_lt
         (Nat.succ_lt_succ (τ i).isLt)⟩
    by_cases h1 : S₁.Nonempty <;> by_cases h2 : S₂.Nonempty
    · rw [hshift S₁ h1, hshift S₂ h2]; exact Nat.succ_inj.symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp h2]; have ⟨a, b⟩ := hlt_b S₁ h1; simp [a.ne, b.ne]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1]; have ⟨a, b⟩ := hlt_b S₂ h2
      simp [a.ne.symm, b.ne.symm]
    · exfalso; rcases hne with ⟨x, hx⟩
      rcases Finset.mem_union.mp hx with h | h <;> [exact h1 ⟨x, h⟩; exact h2 ⟨x, h⟩]
  simp_rw [heq]; exact uniformMeasure_minHashVal_eq_eq_jaccardSim S₁ S₂ hne

/-- Binomial law for `k` independent uniform permutations: `S_k ~ Bin(k, jaccardSim S₁ S₂)`. -/
theorem uniformPerm_matchCount_hasLaw_binomial {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) :
    HasLaw
      (fun τs : Fin k → Equiv.Perm (Fin n) ↦
        ∑ α : Fin k,
          if minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₁ =
              minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₂ then (1 : ℕ) else 0)
      (ProbabilityTheory.binomial k
        ⟨jaccardSim S₁ S₂, jaccardSim_nonneg S₁ S₂, jaccardSim_le_one S₁ S₂⟩)
      (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n)) := by
  let q : Equiv.Perm (Fin n) → Prop :=
    fun τ ↦ minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂
  refine hasLaw_matchCount_binomial_of_iIndepFun
    (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
    (fun α ↦ measurable_pi_apply α) (iIndepFun_pi fun _ ↦ aemeasurable_id) q
    (measurableSet_of_countable_dom _) (jaccardSim_nonneg S₁ S₂) (jaccardSim_le_one S₁ S₂)
    fun α ↦ ?_
  have hmp := (measurePreserving_eval (fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n)) α).map_eq
  change ((Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
      ((Function.eval α) ⁻¹' {τ | q τ})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply α) (measurableSet_of_countable_dom _), hmp,
    ← measureReal_def]; exact uniformMeasure_minHashVal_eq_eq_jaccardSim S₁ S₂ hne

/-- Exact Binomial PMF for `simRU` under `k` independent uniform permutations. -/
theorem uniformPerm_simRU_prob_eq {n k t : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hk : 0 < k) (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) :
    (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n)).real
        {τs | simRU (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₁)
          (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₂) = (t : ℝ) / k} =
      (k.choose t : ℝ) * jaccardSim S₁ S₂ ^ t * (1 - jaccardSim S₁ S₂) ^ (k - t) :=
  simRU_prob_eq_of_hasLaw_binomial (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
    _ _ hk ⟨jaccardSim S₁ S₂, jaccardSim_nonneg S₁ S₂, jaccardSim_le_one S₁ S₂⟩
    (uniformPerm_matchCount_hasLaw_binomial S₁ S₂ hne)

/-- Expectation of `simRU` under `k` independent uniform permutations equals `jaccardSim S₁ S₂`. -/
theorem uniformPerm_simRU_integral {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hk : 0 < k) (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) :
    ∫ τs, simRU (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₁)
        (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₂)
        ∂(Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n)) =
      jaccardSim S₁ S₂ :=
  simRU_integral_of_hasLaw_binomial (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
    _ _ hk ⟨jaccardSim S₁ S₂, jaccardSim_nonneg S₁ S₂, jaccardSim_le_one S₁ S₂⟩
    (uniformPerm_matchCount_hasLaw_binomial S₁ S₂ hne)

/-- Variance of `simRU` under `k` independent uniform permutations. -/
theorem uniformPerm_simRU_variance {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) :
    Var[fun τs ↦ simRU (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₁)
        (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₂);
        Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n)] =
      jaccardSim S₁ S₂ * (1 - jaccardSim S₁ S₂) / k :=
  simRU_variance_of_hasLaw_binomial (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
    _ _ ⟨jaccardSim S₁ S₂, jaccardSim_nonneg S₁ S₂, jaccardSim_le_one S₁ S₂⟩
    (uniformPerm_matchCount_hasLaw_binomial S₁ S₂ hne)

/-- Chebyshev inequality for `simRU` under `k` independent uniform permutations. -/
theorem uniformPerm_simRU_chebyshev {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hk : 0 < k) (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n)).real
        {τs | c ≤ |simRU (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₁)
          (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₂) - jaccardSim S₁ S₂|} ≤
      jaccardSim S₁ S₂ * (1 - jaccardSim S₁ S₂) / (k * c ^ 2) :=
  simRU_chebyshev_of_hasLaw_binomial (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
    _ _
    (measurable_pi_iff.mpr fun α ↦ (measurable_of_countable_dom (fun τ : Equiv.Perm (Fin n) ↦
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁)).comp (measurable_pi_apply α))
    (measurable_pi_iff.mpr fun α ↦ (measurable_of_countable_dom (fun τ : Equiv.Perm (Fin n) ↦
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂)).comp (measurable_pi_apply α))
    hk ⟨jaccardSim S₁ S₂, jaccardSim_nonneg S₁ S₂, jaccardSim_le_one S₁ S₂⟩
    (uniformPerm_matchCount_hasLaw_binomial S₁ S₂ hne) hc

private lemma simRU_infinitePi_eq_sum_range {n : ℕ} (S₁ S₂ : Finset (Fin n)) (k : ℕ)
    (τs : ℕ → Equiv.Perm (Fin n)) :
    simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
        (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂) =
      (k : ℝ)⁻¹ * ∑ α ∈ Finset.range k,
        if minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₁ =
            minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₂ then (1 : ℝ) else 0 := by
  rw [simRU_def, div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> simp

private lemma infinitePi_bernoulli_coords {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n))
    let pI : unitInterval := ⟨jaccardSim S₁ S₂, jaccardSim_nonneg S₁ S₂, jaccardSim_le_one S₁ S₂⟩
    let X : ℕ → (ℕ → Equiv.Perm (Fin n)) → ℝ := fun α τs ↦
      if minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₁ =
          minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₂ then 1 else 0
    (∀ α, HasLaw (X α) Ber((1 : ℝ), 0, pI) P) ∧ iIndepFun X P := by
  intro P pI X
  let f : Equiv.Perm (Fin n) → ℝ := fun τ ↦
    if minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
        minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂ then 1 else 0
  have hlaw0 : HasLaw f Ber((1 : ℝ), 0, pI) (Equiv.Perm.uniformMeasure (Fin n)) := by
    let E : Set (Equiv.Perm (Fin n)) :=
      {τ | minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
        minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂}
    have hind := hasLaw_indicator_one_bernoulliMeasure (M := ℝ)
      (P := Equiv.Perm.uniformMeasure (Fin n)) (measurableSet_of_countable_dom E).nullMeasurableSet
    have hpI : (⟨(Equiv.Perm.uniformMeasure (Fin n)).real E,
        measureReal_nonneg, measureReal_le_one⟩ : unitInterval) = pI :=
      Subtype.ext (uniformMeasure_minHashVal_eq_eq_jaccardSim S₁ S₂ hne)
    rw [show f = E.indicator (1 : Equiv.Perm (Fin n) → ℝ) from funext fun τ ↦ by
      simp [f, E, Set.indicator_apply]]; exact hpI ▸ hind
  exact ⟨fun α ↦ hlaw0.comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n)) α).hasLaw,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n))
      (X := fun _ ↦ f) (fun _ ↦ measurable_of_countable_dom f)⟩

/-- Central Limit Theorem for `simRU` under i.i.d. uniform random permutations of `Fin n` when
`0 < jaccardSim S₁ S₂` and `jaccardSim S₁ S₂ < 1`: standardized by
`√(k / (jaccardSim S₁ S₂ * (1 - jaccardSim S₁ S₂)))`, `simRU` converges in distribution to
`gaussianReal 0 1`. -/
theorem uniformPerm_simRU_tendstoInDistribution_gaussian {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    (S₁ S₂ : Finset (Fin n)) (hpos : 0 < jaccardSim S₁ S₂) (hlt1 : jaccardSim S₁ S₂ < 1) :
    TendstoInDistribution
      (fun (k : ℕ) (τs : ℕ → Equiv.Perm (Fin n)) ↦
        √((k : ℝ) / (jaccardSim S₁ S₂ * (1 - jaccardSim S₁ S₂))) *
          (simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
                 (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂) -
           jaccardSim S₁ S₂))
      atTop Z (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n)) P' := by
  have hne : (S₁ ∪ S₂).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : jaccardSim S₁ S₂ = 0 := by simp [jaccardSim_def, h]
    linarith
  let P := Measure.infinitePi (fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n))
  let sim := jaccardSim S₁ S₂; let v := sim * (1 - sim)
  have hv_pos : 0 < v := mul_pos hpos (sub_pos.mpr hlt1)
  obtain ⟨hlawX, hindepX⟩ := infinitePi_bernoulli_coords S₁ S₂ hne
  let X : ℕ → (ℕ → Equiv.Perm (Fin n)) → ℝ := fun α τs ↦
    if minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₁ =
        minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₂ then 1 else 0
  have hmean : P[X 0] = sim := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlawX 0)
  have hvar : Var[X 0; P] = v := TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlawX 0)
  have hmem : MemLp (X 0) 2 P :=
    memLp_of_bounded (a := (0 : ℝ)) (b := 1) (ae_of_all P fun τs ↦ by
      rw [Set.mem_Icc]; dsimp [X]; split_ifs <;> norm_num)
      (hlawX 0).aemeasurable.aestronglyMeasurable 2
  have hY : HasLaw (fun ω ↦ √v * Z ω) (gaussianReal 0 Var[X 0; P].toNNReal) P' :=
    ⟨(gaussianReal_const_mul hZ (√v)).aemeasurable,
      (gaussianReal_const_mul hZ (√v)).map_eq.trans (by
        congr 1
        · simp
        · ext; simp [Real.sq_sqrt hv_pos.le, hvar, hv_pos.le])⟩
  have hcont := (ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    hY hmem hindepX (fun i ↦ (hlawX i).identDistrib (hlawX 0))).continuous_comp
    (g := fun x : ℝ ↦ (√v)⁻¹ * x) (by fun_prop)
  have heq_lhs : (fun (k : ℕ) (τs : ℕ → Equiv.Perm (Fin n)) ↦
      (√v)⁻¹ * ((√k)⁻¹ * (∑ α ∈ Finset.range k, X α τs - k * P[X 0]))) =
      fun (k : ℕ) (τs : ℕ → Equiv.Perm (Fin n)) ↦ √((k : ℝ) / v) *
        (simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
               (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂) - sim) := by
    funext k τs; rw [simRU_infinitePi_eq_sum_range, hmean, Real.sqrt_div (Nat.cast_nonneg k)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hsqk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hkpos.le
      field_simp [hkpos.ne', (Real.sqrt_pos.mpr hkpos).ne', (Real.sqrt_pos.mpr hv_pos).ne']
      rw [hsqk]
  have heq_rhs : (fun ω ↦ (√v)⁻¹ * (√v * Z ω)) = Z := funext fun ω ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hv_pos).ne', one_mul]
  change TendstoInDistribution (fun k ↦ (fun x ↦ (√v)⁻¹ * x) ∘ _) atTop _ _ _ at hcont
  simpa only [Function.comp_def, heq_lhs, heq_rhs] using hcont

/-- Repaired asymptotic coverage probability for the known-variance CI (`1 / √k`). -/
theorem uniformPerm_simRU_knownVar_ci_tendsto {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (hpos : 0 < jaccardSim S₁ S₂) (hlt1 : jaccardSim S₁ S₂ < 1) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto
      (fun k : ℕ ↦
        (Measure.infinitePi (fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n))).real
          {τs | |simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
                       (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂) -
                  jaccardSim S₁ S₂| ≤
                z * √(jaccardSim S₁ S₂ * (1 - jaccardSim S₁ S₂)) / √k})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n))
  let sim := jaccardSim S₁ S₂; let v := sim * (1 - sim)
  have hv_pos : 0 < v := mul_pos hpos (sub_pos.mpr hlt1)
  have hclt := uniformPerm_simRU_tendstoInDistribution_gaussian
    (HasLaw.id (μ := gaussianReal 0 1)) S₁ S₂ hpos hlt1
  have hnull : (gaussianReal 0 1).map id (frontier (Set.Icc (-z) z)) = 0 := by
    rw [Measure.map_id, frontier_Icc (by linarith), Set.insert_eq]
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have htend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt.tendsto hnull
  have htend_real : Tendsto (fun k : ℕ ↦ (P.map (fun τs : ℕ → Equiv.Perm (Fin n) ↦
      √((k : ℝ) / v) *
        (simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
               (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂) -
          sim))).real (Set.Icc (-z) z))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
    have hmap_id : (Measure.map id (gaussianReal 0 1)) (Set.Icc (-z) z) =
        (gaussianReal 0 1) (Set.Icc (-z) z) := by rw [Measure.map_id]
    simpa only [Function.comp_def, measureReal_def, ProbabilityMeasure.coe_mk, hmap_id,
      sim, v, P] using (ENNReal.tendsto_toReal (measure_ne_top ((gaussianReal 0 1).map id) _)).comp
      htend
  refine htend_real.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqk : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hkpos
  have hsqv : 0 < √v := Real.sqrt_pos.mpr hv_pos
  rw [measureReal_def, Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable k)
    measurableSet_Icc, ← measureReal_def]; congr 1; ext τs
  let a := |simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
                  (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂) - sim|
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, abs_mul,
    Real.sqrt_div hkpos.le, abs_div, abs_of_pos hsqk,
    show jaccardSim S₁ S₂ * (1 - jaccardSim S₁ S₂) = v from rfl, abs_of_pos hsqv]
  change √(k : ℝ) / √v * a ≤ z ↔ a ≤ z * √v / √(k : ℝ)
  exact ⟨fun h ↦ (le_div_iff₀ hsqk).mpr (by
      have h1 := mul_le_mul_of_nonneg_right h hsqv.le
      rwa [show √(k : ℝ) / √v * a * √v = a * √(k : ℝ) from by field_simp [hsqv.ne']] at h1),
    fun h ↦ by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hsqv).mpr (by
        have h1 := (le_div_iff₀ hsqk).mp h
        rwa [mul_comm (√(k : ℝ)) a])⟩

private lemma abs_sqrt_sub_one_le {u : ℝ} (hu : 0 ≤ u) : |√u - 1| ≤ |u - 1| := by
  have hpos : 0 < √u + 1 := by positivity
  have hmul : |√u - 1| * (√u + 1) = |u - 1| := by
    rw [← abs_of_pos hpos, ← abs_mul]; congr 1; nlinarith [Real.mul_self_sqrt hu]
  calc |√u - 1| = |√u - 1| * 1 := (mul_one _).symm
    _ ≤ |√u - 1| * (√u + 1) := mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg u])
        (abs_nonneg _)
    _ = |u - 1| := hmul

private lemma infinitePi_simRU_chebyshev {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hk : 0 < k) (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) {c : ℝ} (hc : 0 < c) :
    (Measure.infinitePi (fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n))).real
        {τs | c ≤ |simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
                         (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂) -
                    jaccardSim S₁ S₂|} ≤
      jaccardSim S₁ S₂ * (1 - jaccardSim S₁ S₂) / (k * c ^ 2) := by
  let μ : ℕ → Measure (Equiv.Perm (Fin n)) := fun _ ↦ Equiv.Perm.uniformMeasure (Fin n)
  let P := Measure.infinitePi μ
  let Qk := Measure.pi (fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
  let proj : (ℕ → Equiv.Perm (Fin n)) → (Fin k → Equiv.Perm (Fin n)) := fun τs α ↦ τs α.1
  have hproj : MeasurePreserving proj P Qk := by
    refine ⟨measurable_pi_iff.mpr fun α ↦ measurable_pi_apply α.1, ?_⟩
    have hind : iIndepFun (fun (α : Fin k) (τs : ℕ → Equiv.Perm (Fin n)) ↦ τs α.1) P :=
      (iIndepFun_infinitePi (X := fun _ (τ : Equiv.Perm (Fin n)) ↦ τ)
        (fun _ ↦ measurable_id)).precomp Fin.val_injective
    rw [show P.map proj = P.map (fun τs (α : Fin k) ↦ τs α.1) from rfl,
      hind.map_fun_eq_pi_map (fun α ↦ (measurable_pi_apply α.1).aemeasurable)]
    congr 1; funext α; exact (measurePreserving_eval_infinitePi μ α.1).map_eq
  let B : Set (Fin k → Equiv.Perm (Fin n)) := {τs |
    c ≤ |simRU (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₁)
               (fun α ↦ minHashVal (n + 1) (fun i ↦ (τs α i).1 + 1) S₂) - jaccardSim S₁ S₂|}
  have hm_set : MeasurableSet B := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_simRU_fun
      (measurable_pi_iff.mpr fun α ↦ (measurable_of_countable_dom (fun τ : Equiv.Perm (Fin n) ↦
        minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁)).comp (measurable_pi_apply α))
      (measurable_pi_iff.mpr fun α ↦ (measurable_of_countable_dom (fun τ : Equiv.Perm (Fin n) ↦
        minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂)).comp (measurable_pi_apply α))).sub
      measurable_const))
  change P.real (proj ⁻¹' B) ≤ _
  rw [measureReal_def, hproj.measure_preimage hm_set.nullMeasurableSet, ← measureReal_def]
  exact uniformPerm_simRU_chebyshev hk S₁ S₂ hne hc

/-- Repaired asymptotic coverage probability for the studentized CI (`1 / √k`). -/
theorem uniformPerm_simRU_studentized_ci_tendsto {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (hpos : 0 < jaccardSim S₁ S₂) (hlt1 : jaccardSim S₁ S₂ < 1) {z : ℝ} (hz : 0 < z) :
    Tendsto
      (fun k : ℕ ↦
        (Measure.infinitePi (fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n))).real
          {τs | |simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
                       (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂) -
                  jaccardSim S₁ S₂| ≤
                z * √(simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
                            (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂) *
                        (1 - simRU (fun α : Fin k ↦
                                      minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
                                   (fun α : Fin k ↦
                                      minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂))) /
                  √k})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  have hne : (S₁ ∪ S₂).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : jaccardSim S₁ S₂ = 0 := by simp [jaccardSim_def, h]
    linarith
  let P := Measure.infinitePi (fun _ : ℕ ↦ Equiv.Perm.uniformMeasure (Fin n))
  let sim := jaccardSim S₁ S₂; let v := sim * (1 - sim)
  have hv_pos : 0 < v := mul_pos hpos (sub_pos.mpr hlt1)
  let simHat : ℕ → (ℕ → Equiv.Perm (Fin n)) → ℝ := fun k τs ↦
    simRU (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₁)
          (fun α : Fin k ↦ minHashVal (n + 1) (fun i ↦ (τs α.1 i).1 + 1) S₂)
  let W : ℕ → (ℕ → Equiv.Perm (Fin n)) → ℝ := fun k τs ↦ √((k : ℝ) / v) * (simHat k τs - sim)
  let R : ℕ → (ℕ → Equiv.Perm (Fin n)) → ℝ := fun k τs ↦ √(simHat k τs * (1 - simHat k τs) / v)
  let Y : ℕ → (ℕ → Equiv.Perm (Fin n)) → ℝ := fun k τs ↦ - (z * (R k τs - 1))
  have hsimHat_meas : ∀ k, Measurable (simHat k) := fun k ↦ measurable_simRU_fun
    (measurable_pi_iff.mpr fun α ↦ (measurable_of_countable_dom (fun τ : Equiv.Perm (Fin n) ↦
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁)).comp (measurable_pi_apply α.1))
    (measurable_pi_iff.mpr fun α ↦ (measurable_of_countable_dom (fun τ : Equiv.Perm (Fin n) ↦
      minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂)).comp (measurable_pi_apply α.1))
  have hclt := uniformPerm_simRU_tendstoInDistribution_gaussian
    (HasLaw.id (μ := gaussianReal 0 1)) S₁ S₂ hpos hlt1
  have hYmeas : ∀ k, AEMeasurable (Y k) P := fun k ↦ (measurable_const.mul
    (((((hsimHat_meas k).mul (measurable_const.sub (hsimHat_meas k))).div_const v).sqrt).sub
      measurable_const)).neg.aemeasurable
  have hYt : TendstoInMeasure P Y atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
    have hbound : ∀ k : ℕ, 0 < k → P.real {τs | ε ≤ ‖Y k τs - 0‖} ≤ v / (k * (ε * v / z) ^ 2) := by
      intro k hk; refine (measureReal_mono fun τs hτs ↦ ?_).trans
        (infinitePi_simRU_chebyshev hk S₁ S₂ hne (by positivity))
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_pos hz, Y] at hτs ⊢
      have h01 : 0 ≤ simHat k τs ∧ simHat k τs ≤ 1 := ⟨simRU_nonneg _ _, simRU_le_one _ _⟩
      have hR1 : |R k τs - 1| ≤ |simHat k τs - sim| / v := by
        have hstep := abs_sqrt_sub_one_le (div_nonneg (mul_nonneg h01.1 (sub_nonneg.mpr h01.2))
          hv_pos.le)
        rw [show simHat k τs * (1 - simHat k τs) / v - 1 =
            (simHat k τs - sim) * (1 - simHat k τs - sim) / v from by field_simp [hv_pos.ne']; ring,
          abs_div, abs_of_pos hv_pos, abs_mul] at hstep
        have hfac : |1 - simHat k τs - sim| ≤ 1 := abs_le.mpr
          ⟨by linarith [h01.1, h01.2, hpos, hlt1], by linarith [h01.1, h01.2, hpos, hlt1]⟩
        exact hstep.trans (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) hfac) hv_pos.le)
      have h2 : ε / z * v ≤ |simHat k τs - sim| :=
        (le_div_iff₀ hv_pos).mp (((div_le_iff₀' hz).mpr hτs).trans hR1)
      linarith [show ε * v / z = ε / z * v by ring]
    have htend0 : Tendsto (fun k : ℕ ↦ v / ((k : ℝ) * (ε * v / z) ^ 2)) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ v / ((k : ℝ) * (ε * v / z) ^ 2)) =
          fun k : ℕ ↦ (v / (ε * v / z) ^ 2) * (k : ℝ)⁻¹ from funext fun k ↦ by
            simp only [div_eq_mul_inv, mul_inv]; ring, ← mul_zero (v / (ε * v / z) ^ 2)]
      exact tendsto_const_nhds.mul tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (by filter_upwards [eventually_gt_atTop 0] with k hk using hbound k hk)
  have hS_clt : TendstoInDistribution (fun k τs ↦ |W k τs| + Y k τs) atTop (fun x : ℝ ↦ |x|)
      (fun _ ↦ P) (gaussianReal 0 1) := by
    change TendstoInDistribution (fun k ↦ (fun τs ↦ |W k τs|) + Y k) atTop
      (fun x : ℝ ↦ |x|) (fun _ ↦ P) (gaussianReal 0 1)
    simpa only [Function.comp_def, id_eq, add_zero, W, simHat, sim, v, P] using
      (hclt.continuous_comp (g := abs) continuous_abs).add_of_tendstoInMeasure_const hYt hYmeas
  have hnull_abs : (gaussianReal 0 1).map (fun x : ℝ ↦ |x|) (frontier (Set.Iic z)) = 0 := by
    rw [frontier_Iic, Measure.map_apply continuous_abs.measurable (measurableSet_singleton z)]
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hnull : (gaussianReal 0 1) ({z, -z} : Set ℝ) = 0 := by
      rw [Set.insert_eq]; exact measure_union_null (measure_singleton _) (measure_singleton _)
    exact measure_mono_null (fun x hx ↦ (abs_eq hz.le).mp hx) hnull
  have htend_abs :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hS_clt.tendsto hnull_abs
  have htend_lim : ((gaussianReal 0 1).map (fun x : ℝ ↦ |x|)).real (Set.Iic z) =
      (gaussianReal 0 1).real (Set.Icc (-z) z) := by
    rw [map_measureReal_apply continuous_abs.measurable measurableSet_Iic]
    congr 1; ext x; simp [abs_le]
  have htend_real : Tendsto (fun k : ℕ ↦ (P.map (fun τs ↦ |W k τs| + Y k τs)).real (Set.Iic z))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
    rw [← htend_lim]; simpa only [Function.comp_def, measureReal_def, ProbabilityMeasure.coe_mk]
      using (ENNReal.tendsto_toReal (measure_ne_top ((gaussianReal 0 1).map _) _)).comp htend_abs
  refine htend_real.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqk : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hkpos
  have hsqv : 0 < √v := Real.sqrt_pos.mpr hv_pos
  rw [measureReal_def, Measure.map_apply_of_aemeasurable (hS_clt.forall_aemeasurable k)
    measurableSet_Iic, ← measureReal_def]; congr 1; ext τs
  let a := |simHat k τs - sim|; let b := √(simHat k τs * (1 - simHat k τs))
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, W, Y, R, abs_mul,
    Real.sqrt_div hkpos.le, abs_div, abs_of_pos hsqk, abs_of_pos hsqv]
  rw [Real.sqrt_div (mul_nonneg (simRU_nonneg _ _) (sub_nonneg.mpr (simRU_le_one _ _)))]
  change √(k : ℝ) / √v * a + -(z * (b / √v - 1)) ≤ z ↔ a ≤ z * b / √(k : ℝ)
  rw [show √(k : ℝ) / √v * a + -(z * (b / √v - 1)) ≤ z ↔ √(k : ℝ) / √v * a ≤ z * (b / √v) from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact ⟨fun h ↦ (le_div_iff₀' hsqk).mpr (by
      have h3 := mul_le_mul_of_nonneg_right h hsqv.le
      rwa [show √(k : ℝ) / √v * a * √v = √(k : ℝ) * a from by field_simp [hsqv.ne'],
        show z * (b / √v) * √v = z * b from by field_simp [hsqv.ne']] at h3),
    fun h ↦ by
      have h3 := div_le_div_of_nonneg_right ((le_div_iff₀' hsqk).mp h) hsqv.le
      rwa [show √(k : ℝ) * a / √v = √(k : ℝ) / √v * a from by ring,
        show z * b / √v = z * (b / √v) from by ring] at h3⟩

end Section3IVC

end Papers.arxiv_2209_10031
