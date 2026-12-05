module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2206_02455.Model

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Information-Theoretic Minimax Lower Bound for Flip Probability Estimation

Genie-aided total variation upper bound and Le Cam minimax lower bounds for estimating the Markov
flip probability `δ` from `n = 2 * m` one-dimensional observations `U_i = t * S_i + W_i` in the
binary Markov Gaussian mixture model of *Mean Estimation in High-Dimensional Binary Markov Gaussian
Mixture Models* (`arXiv:2206.02455`):

1. **Genie-aided total variation bound**: `[0, 1]`-normalized total variation `totalVariationProb`,
   even-sign genie observation law `genieFlipMeasure`, two-step `(G_i, X_i)` block factorization,
   and Pinsker/chi-square bound (`lem14_tv_bound_flip_estimation`).
2. **Minimax lower bound**: `1 / (32 √n)` minimax risk lower bound over all randomized
   Markov-kernel estimators (`prop5_impossibility_flip_estimation`) and deterministic estimators
   (`prop5_impossibility_flip_estimation_det`) when `0 ≤ t ≤ 1 / √2`.

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Appendix D.2, Lemma `\ref{lem:A total variation bound for flip estimation}`:
    `totalVariationProb`, `abs_measureReal_sub_le_totalVariationProb`,
    `totalVariationProb_le_sqrt_klDiv`, `evenSigns`, `genieFlipSample`, `genieFlipMeasure`,
    `genieFlipMeasure_map_snd`, `lem14_tv_bound_flip_estimation`.
  - Section 3, Proposition `\ref{prop: impossibility lower bound for flip probability estimation}`:
    `prop5_impossibility_flip_estimation`, `prop5_impossibility_flip_estimation_det`.

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2206_02455

/-! ### 1. Genie-Aided Total Variation Bound -/

section GenieTVBound
private def evenOddEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun | Sum.inl i => ⟨2 * i.val, by omega⟩ | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  invFun j := if hj : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
    else Sum.inr ⟨j.val / 2, by omega⟩
  left_inv x := by
    rcases x with i | i
    · have h : (2 * i.val) % 2 = 0 := Nat.mul_mod_right 2 i.val
      simp only [h, dite_true, Sum.inl.injEq]; ext; dsimp; omega
    · have h : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [h, dite_false, Sum.inr.injEq]; ext; dsimp; omega
  right_inv j := by
    by_cases hj : j.val % 2 = 0 <;> simp only [hj, dite_true, dite_false] <;> ext <;> dsimp <;>
      omega

private lemma boolBernoulli_true_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p).real {true} = p := by
  let s₁ : Fin 2 → Bool := markovPathFromInnovations (false, fun _ : Fin 1 ↦ true)
  let s₂ : Fin 2 → Bool := markovPathFromInnovations (true, fun _ : Fin 1 ↦ true)
  have hs1 : (markovSignMeasure 1 p).real {s₁} = (1 / 2) * p := by
    rw [markovSignMeasure_real_singleton hp0 hp1, Fin.prod_univ_one]
    have h1 : s₁ (0 : Fin 1).succ = true := rfl
    have h0 : s₁ (0 : Fin 1).castSucc = false := rfl
    rw [h1, h0]; simp
  have hs2 : (markovSignMeasure 1 p).real {s₂} = (1 / 2) * p := by
    rw [markovSignMeasure_real_singleton hp0 hp1, Fin.prod_univ_one]
    have h1 : s₂ (0 : Fin 1).succ = false := rfl
    have h0 : s₂ (0 : Fin 1).castSucc = true := rfl
    rw [h1, h0]; simp
  have hne : s₁ ≠ s₂ := fun h ↦ by have := congrFun h 0; simp [s₁, s₂] at this
  have hpre : markovPathFromInnovations ⁻¹' ({s₁} ∪ {s₂}) =
      Set.univ ×ˢ Set.univ.pi (fun _ : Fin 1 ↦ ({true} : Set Bool)) := by
    ext ⟨b, f⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff,
      (markovPathFromInnovations_bijective 1).1.eq_iff, s₁, s₂, Prod.mk.injEq, Set.mem_prod,
      Set.mem_univ, true_and, Set.mem_univ_pi]
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) _ <;> rfl
    · have hfeq : f = fun _ ↦ true := funext hf
      cases b <;> simp [hfeq]
  have hunion : (markovSignMeasure 1 p).real ({s₁} ∪ {s₂}) = p := by
    rw [measureReal_union (Set.disjoint_singleton.mpr hne) (.of_discrete), hs1, hs2]; ring
  rw [markovSignMeasure_def,
    map_measureReal_apply (markovPathFromInnovations_measurable 1) (.of_discrete), hpre,
    markovInnovationMeasure_def, Measure.real, Measure.prod_prod, measure_univ, one_mul,
    Measure.pi_pi, Fin.prod_univ_one] at hunion
  exact hunion

private lemma boolBernoulli_false_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p).real {false} = 1 - p := by
  have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  have h := probReal_compl_eq_one_sub (μ := boolBernoulli p) (s := {true}) (.of_discrete)
  rwa [hc, boolBernoulli_true_real hp0 hp1] at h

/-- `[0, 1]`-normalized total variation distance `(1 / 2) * MeasureTheory.tvDist μ ν` matching the
convention `d_{\mathrm{TV}}(P, Q) = \sup_A |P(A) - Q(A)| = \frac{1}{2} \|P - Q\|_1`. -/
noncomputable def totalVariationProb {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  (1 / 2) * MeasureTheory.tvDist μ ν

/-- Explicit unfolding of `totalVariationProb`. -/
lemma totalVariationProb_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    totalVariationProb μ ν = (1 / 2) * MeasureTheory.tvDist μ ν := rfl

/-- Variational bound `|μ.real A - ν.real A| ≤ totalVariationProb μ ν` for probability measures. -/
theorem abs_measureReal_sub_le_totalVariationProb {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ totalVariationProb μ ν := by
  have hetv : ∀ (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      P.real A - Q.real A ≤ (1 / 2) * tvDist P Q := fun P Q _ _ ↦ by
    have h2 : etvDist P Q ≤ 2 * (etvDist P Q / 2) :=
      le_of_eq (ENNReal.mul_div_cancel (by norm_num) (by simp)).symm
    have hle := (etvDist_le_two_mul_iff (by simp)).mp h2 A hA
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q A,
      ENNReal.div_ne_top (etvDist_ne_top P Q) (by norm_num)⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top Q A)
        (ENNReal.div_ne_top (etvDist_ne_top P Q) (by norm_num)),
      ENNReal.toReal_div, ENNReal.toReal_ofNat] at hreal
    change P.real A ≤ Q.real A + tvDist P Q / 2 at hreal; linarith
  rw [totalVariationProb_def, abs_sub_le_iff]
  exact ⟨hetv μ ν, (hetv ν μ).trans_eq (by rw [tvDist_comm])⟩

/-- Pinsker's inequality for `[0, 1]`-normalized total variation distance. -/
theorem totalVariationProb_le_sqrt_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : InformationTheory.klDiv μ ν ≠ ⊤) :
    totalVariationProb μ ν ≤ Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2) := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin)
    (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν))
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  change tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal at hreal
  rw [totalVariationProb_def, ← Real.sqrt_sq (mul_nonneg (by positivity) tvDist_nonneg)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma isHahnDecomposition_rnDeriv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsHahnDecomposition μ ν {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x} := by
  let ρ := μ + ν
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := by
    dsimp [ρ]; rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right μ
  let s : Set α := {x | μ.rnDeriv ρ x ≤ ν.rnDeriv ρ x}
  have hs : MeasurableSet s :=
    measurableSet_le (Measure.measurable_rnDeriv μ ρ) (Measure.measurable_rnDeriv ν ρ)
  exact
    { measurableSet := hs
      le_on := Measure.le_iff.mpr fun t ht ↦ by
        change (μ.restrict s) t ≤ (ν.restrict s) t
        rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
        conv_lhs => rw [← μ.withDensity_rnDeriv_eq ρ hμρ, withDensity_apply _ (ht.inter hs)]
        conv_rhs => rw [← ν.withDensity_rnDeriv_eq ρ hνρ, withDensity_apply _ (ht.inter hs)]
        exact setLIntegral_mono' (ht.inter hs) fun x hxs ↦ hxs.2
      ge_on_compl := Measure.le_iff.mpr fun t ht ↦ by
        change (ν.restrict sᶜ) t ≤ (μ.restrict sᶜ) t
        rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
        conv_lhs => rw [← ν.withDensity_rnDeriv_eq ρ hνρ, withDensity_apply _ (ht.inter hs.compl)]
        conv_rhs => rw [← μ.withDensity_rnDeriv_eq ρ hμρ, withDensity_apply _ (ht.inter hs.compl)]
        exact setLIntegral_mono' (ht.inter hs.compl) fun x hxs ↦ le_of_not_ge hxs.2 }

private lemma hetvDist_half_of_hahn {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α}
    (hhahn : IsHahnDecomposition μ ν s) :
    μ sᶜ - ν sᶜ = etvDist μ ν / 2 := by
  have hs : MeasurableSet s := hhahn.measurableSet
  have h1 : ν s - μ s = μ sᶜ - ν sᶜ := by
    have hle : μ s ≤ ν s := by simpa [Measure.restrict_apply_univ] using hhahn.le_on .univ
    have hge : ν sᶜ ≤ μ sᶜ := by simpa [Measure.restrict_apply_univ] using hhahn.ge_on_compl .univ
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_sub_of_le hle (by finiteness),
      ENNReal.toReal_sub_of_le hge (by finiteness)]
    have hμr := probReal_compl_eq_one_sub (μ := μ) hs
    have hνr := probReal_compl_eq_one_sub (μ := ν) hs
    change (ν s).toReal - (μ s).toReal = (μ sᶜ).toReal - (ν sᶜ).toReal
    change (μ sᶜ).toReal = 1 - (μ s).toReal at hμr
    change (ν sᶜ).toReal = 1 - (ν s).toReal at hνr
    linarith
  rw [hhahn.etvDist_eq, h1, ← mul_two, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]

private lemma totalVariationProb_comp_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (η : Kernel α β) [IsMarkovKernel η] :
    totalVariationProb (η ∘ₘ μ) (η ∘ₘ ν) ≤ totalVariationProb μ ν := by
  let hhahn := isHahnDecomposition_rnDeriv μ ν
  let s : Set α := {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}
  have hs : MeasurableSet s := hhahn.measurableSet
  have hetv : etvDist (η ∘ₘ μ) (η ∘ₘ ν) ≤ etvDist μ ν := by
    calc etvDist (η ∘ₘ μ) (η ∘ₘ ν) ≤ 2 * (etvDist μ ν / 2) := by
          rw [etvDist_le_two_mul_iff (by simp)]
          intro A hA
          rw [Measure.bind_apply hA η.aemeasurable, Measure.bind_apply hA η.aemeasurable,
            ← lintegral_add_compl (μ := μ) (fun x ↦ η x A) hs,
            ← lintegral_add_compl (μ := ν) (fun x ↦ η x A) hs, ← hetvDist_half_of_hahn μ ν hhahn]
          have hon_s : ∫⁻ x in s, η x A ∂μ ≤ ∫⁻ x in s, η x A ∂ν :=
            lintegral_mono' hhahn.le_on le_rfl
          let δμ := μ.restrict sᶜ - ν.restrict sᶜ
          have hdecomp : μ.restrict sᶜ = δμ + ν.restrict sᶜ :=
            (Measure.sub_add_cancel_of_le hhahn.ge_on_compl).symm
          have hon_sc : ∫⁻ x in sᶜ, η x A ∂μ ≤ ∫⁻ x in sᶜ, η x A ∂ν + (μ sᶜ - ν sᶜ) := by
            rw [hdecomp, lintegral_add_measure, add_comm]
            gcongr
            calc ∫⁻ x, η x A ∂δμ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂δμ := lintegral_mono fun _ ↦ prob_le_one
              _ = μ sᶜ - ν sᶜ := by
                  rw [lintegral_const, one_mul]
                  dsimp [δμ]
                  rw [Measure.sub_apply .univ hhahn.ge_on_compl, Measure.restrict_apply_univ,
                    Measure.restrict_apply_univ]
          exact (add_le_add hon_s hon_sc).trans_eq (by ac_rfl)
      _ = etvDist μ ν := ENNReal.mul_div_cancel (by norm_num) (by simp)
  rw [totalVariationProb_def, totalVariationProb_def]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (etvDist_ne_top μ ν) hetv) (by positivity)

/-- Even-indexed latent sign subsequence `(S_0, S_2, ..., S_{2m})` revealed by the genie. -/
def evenSigns (m : ℕ) (s : Fin (2 * m + 1) → Bool) : Fin (m + 1) → Bool :=
  fun k ↦ s ⟨2 * k.val, by omega⟩

/-- Coordinate evaluation of `evenSigns`. -/
@[simp, grind =] lemma evenSigns_apply (m : ℕ) (s : Fin (2 * m + 1) → Bool) (k : Fin (m + 1)) :
    evenSigns m s k = s ⟨2 * k.val, by omega⟩ := rfl

/-- Genie-aided sample map returning `(evenSigns m s, oneDimMarkovSample t (s, w))`. -/
noncomputable def genieFlipSample (m : ℕ) (t : ℝ)
    (sw : (Fin (2 * m + 1) → Bool) × (Fin (2 * m) → ℝ)) :
    (Fin (m + 1) → Bool) × (Fin (2 * m) → ℝ) :=
  (evenSigns m sw.1, oneDimMarkovSample t sw)

/-- Explicit unfolding of `genieFlipSample`. -/
lemma genieFlipSample_def (m : ℕ) (t : ℝ)
    (sw : (Fin (2 * m + 1) → Bool) × (Fin (2 * m) → ℝ)) :
    genieFlipSample m t sw = (evenSigns m sw.1, oneDimMarkovSample t sw) := rfl

/-- Joint law of `(evenSigns m S, U)` under `oneDimMarkovJointMeasure (2 * m) δ`. -/
noncomputable def genieFlipMeasure (m : ℕ) (δ t : ℝ) :
    Measure ((Fin (m + 1) → Bool) × (Fin (2 * m) → ℝ)) :=
  (oneDimMarkovJointMeasure (2 * m) δ).map (genieFlipSample m t)

/-- Explicit unfolding of `genieFlipMeasure`. -/
lemma genieFlipMeasure_def (m : ℕ) (δ t : ℝ) :
    genieFlipMeasure m δ t = (oneDimMarkovJointMeasure (2 * m) δ).map (genieFlipSample m t) := rfl

private lemma measurable_genieFlipSample (m : ℕ) (t : ℝ) : Measurable (genieFlipSample m t) :=
  ((Measurable.of_discrete (f := evenSigns m)).comp measurable_fst).prodMk
    (measurable_oneDimMarkovSample t)

instance isProbabilityMeasure_genieFlipMeasure (m : ℕ) (δ t : ℝ) :
    IsProbabilityMeasure (genieFlipMeasure m δ t) :=
  ⟨by rw [genieFlipMeasure_def, Measure.map_apply (measurable_genieFlipSample m t) .univ]; simp⟩

/-- Marginalizing out the genie's even-indexed signs recovers `oneDimMarkovMeasure (2 * m) δ t`. -/
theorem genieFlipMeasure_map_snd (m : ℕ) (δ t : ℝ) :
    (genieFlipMeasure m δ t).map Prod.snd = oneDimMarkovMeasure (2 * m) δ t := by
  rw [genieFlipMeasure_def, Measure.map_map measurable_snd (measurable_genieFlipSample m t)]; rfl

private lemma klDiv_pi_le_sum {α : Type*} [MeasurableSpace α] :
    ∀ {N : ℕ} (μs νs : Fin N → Measure α)
      [∀ j, IsProbabilityMeasure (μs j)] [∀ j, IsProbabilityMeasure (νs j)],
      klDiv (Measure.pi μs) (Measure.pi νs) ≤ ∑ j : Fin N, klDiv (μs j) (νs j)
  | 0, μs, νs, _, _ => by rw [Measure.pi_of_empty μs, Measure.pi_of_empty νs, klDiv_self]; simp
  | N + 1, μs, νs, _, _ => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ α) 0).symm
    have hμ : ((μs 0).prod (Measure.pi fun j : Fin N ↦ μs ((0 : Fin (N + 1)).succAbove j))).map e =
        Measure.pi μs := (measurePreserving_piFinSuccAbove μs 0).symm.map_eq
    have hν : ((νs 0).prod (Measure.pi fun j : Fin N ↦ νs ((0 : Fin (N + 1)).succAbove j))).map e =
        Measure.pi νs := (measurePreserving_piFinSuccAbove νs 0).symm.map_eq
    rw [← hμ, ← hν, Fin.sum_univ_succ]
    simp only [Fin.succAbove_zero] at *
    exact (InformationTheory.klDiv_map_le _ _ e.measurable).trans
      (TauCeti.klDiv_prod_prod.le.trans (add_le_add le_rfl (klDiv_pi_le_sum _ _)))

/-! #### Two-step block factorization of `genieFlipMeasure` -/

private noncomputable def blockInputLaw (δ : ℝ) : Measure ((Bool × Bool) × ℝ) :=
  ((boolBernoulli δ).prod (boolBernoulli δ)).prod (gaussianReal 0 1)

private instance (δ : ℝ) : IsProbabilityMeasure (blockInputLaw δ) := by
  unfold blockInputLaw; infer_instance

private noncomputable def blockMap (t : ℝ) (bw : (Bool × Bool) × ℝ) : Bool × ℝ :=
  (xor bw.1.1 bw.1.2, -t * signVal bw.1.1 + bw.2)

private lemma measurable_blockMap (t : ℝ) : Measurable (blockMap t) := by
  refine ((Measurable.of_discrete (f := fun p : Bool × Bool ↦ xor p.1 p.2)).comp
    measurable_fst).prodMk ?_
  exact (measurable_const.mul (measurable_signVal.comp
    (measurable_fst.comp measurable_fst))).add measurable_snd

private noncomputable def blockLaw (δ t : ℝ) : Measure (Bool × ℝ) :=
  (blockInputLaw δ).map (blockMap t)

private instance (δ t : ℝ) : IsProbabilityMeasure (blockLaw δ t) :=
  ⟨by rw [blockLaw, Measure.map_apply (measurable_blockMap t) .univ]; simp⟩

private noncomputable def reconstructGenie (m : ℕ) (t : ℝ)
    (x : Bool × (Fin m → Bool × ℝ) × (Fin m → ℝ)) :
    (Fin (m + 1) → Bool) × (Fin (2 * m) → ℝ) :=
  let e := markovPathFromInnovations (x.1, fun i ↦ (x.2.1 i).1)
  (e, fun j ↦
    if _hj : j.val % 2 = 0 then
      signVal (e ⟨j.val / 2, by omega⟩) * (x.2.1 ⟨j.val / 2, by omega⟩).2
    else
      t * signVal (e ⟨j.val / 2 + 1, by omega⟩) + x.2.2 ⟨j.val / 2, by omega⟩)

private lemma measurable_reconstructGenie (m : ℕ) (t : ℝ) :
    Measurable (reconstructGenie m t) := by
  have hm_e : Measurable (fun x : Bool × (Fin m → Bool × ℝ) × (Fin m → ℝ) ↦
      markovPathFromInnovations (x.1, fun i ↦ (x.2.1 i).1)) :=
    (markovPathFromInnovations_measurable m).comp
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))
  refine hm_e.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
  split_ifs
  · exact (measurable_signVal.comp ((measurable_pi_apply _).comp hm_e)).mul
      (measurable_snd.comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)))
  · exact (measurable_const.mul (measurable_signVal.comp ((measurable_pi_apply _).comp hm_e))).add
      ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))

private lemma evenSigns_markovPathFromInnovations {m : ℕ} (sf : Bool × (Fin (2 * m) → Bool)) :
    evenSigns m (markovPathFromInnovations sf) =
      markovPathFromInnovations (sf.1,
        fun i : Fin m ↦ xor (sf.2 ⟨2 * i.val, by omega⟩) (sf.2 ⟨2 * i.val + 1, by omega⟩)) := by
  ext k
  induction k using Fin.induction with
  | zero =>
    simp [evenSigns, show (⟨0, by omega⟩ : Fin (2 * m + 1)) = 0 from rfl,
      markovPathFromInnovations_zero]
  | succ i ih =>
    have hstep1 : (⟨2 * (i.succ).val, by omega⟩ : Fin (2 * m + 1)) =
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)).succ := by ext; simp [Fin.val_succ]; omega
    have hstep0 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)).castSucc =
        (⟨2 * i.val, by omega⟩ : Fin (2 * m)).succ := by ext; simp
    have hcast : markovPathFromInnovations sf (⟨2 * i.val, by omega⟩ : Fin (2 * m)).castSucc =
        evenSigns m (markovPathFromInnovations sf) i.castSucc := by
      rw [evenSigns_apply]; congr 1
    rw [evenSigns_apply, hstep1, markovPathFromInnovations_succ, hstep0,
      markovPathFromInnovations_succ, hcast, ih,
      markovPathFromInnovations_succ, Bool.xor_assoc]

private lemma measurePreserving_splitEvenOdd {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (m : ℕ) :
    MeasurePreserving
      (fun g : Fin (2 * m) → α ↦
        (fun i : Fin m ↦ g ⟨2 * i.val, by omega⟩, fun i : Fin m ↦ g ⟨2 * i.val + 1, by omega⟩))
      (Measure.pi fun _ : Fin (2 * m) ↦ ν)
      ((Measure.pi fun _ : Fin m ↦ ν).prod (Measure.pi fun _ : Fin m ↦ ν)) := by
  have hmp1 := measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin m ↦ ν) (evenOddEquiv m).symm
  have hcomp := (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m ↦ ν)).comp hmp1
  have hfun : (⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin m ⊕ Fin m ↦ α) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m ↦ α) (evenOddEquiv m).symm)) =
      fun g : Fin (2 * m) → α ↦
        (fun i : Fin m ↦ g ⟨2 * i.val, by omega⟩, fun i : Fin m ↦ g ⟨2 * i.val + 1, by omega⟩) := by
    ext g i <;> simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, evenOddEquiv]
  rwa [hfun] at hcomp

private lemma genieFlipMeasure_eq_map_reconstruct (m : ℕ) (δ t : ℝ) :
    genieFlipMeasure m δ t =
      ((boolBernoulli (1 / 2)).prod
        ((Measure.pi fun _ : Fin m ↦ blockLaw δ t).prod
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))).map (reconstructGenie m t) := by
  let μ_in := markovInnovationMeasure (2 * m) δ
  let μ_W := Measure.pi fun _ : Fin (2 * m) ↦ gaussianReal 0 1
  let unTwist : ((Bool × (Fin (2 * m) → Bool)) × (Fin (2 * m) → ℝ)) →
      (Fin (2 * m + 1) → Bool) × (Fin (2 * m) → ℝ) := fun sfW ↦
    let s := markovPathFromInnovations sfW.1
    (s, fun j ↦ (if hj : j.val % 2 = 0 then signVal (s ⟨j.val, by omega⟩) else 1) * sfW.2 j)
  have hm_unTwist : Measurable unTwist := by
    have hm_s : Measurable (fun sfW : (Bool × (Fin (2 * m) → Bool)) × (Fin (2 * m) → ℝ) ↦
        markovPathFromInnovations sfW.1) :=
      (markovPathFromInnovations_measurable (2 * m)).comp measurable_fst
    refine hm_s.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
    split_ifs
    · exact (measurable_signVal.comp ((measurable_pi_apply _).comp hm_s)).mul
        ((measurable_pi_apply j).comp measurable_snd)
    · exact measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)
  have hunTwist_map : (μ_in.prod μ_W).map unTwist = oneDimMarkovJointMeasure (2 * m) δ := by
    ext E hE
    rw [Measure.map_apply hm_unTwist hE, Measure.prod_apply (hm_unTwist hE),
      oneDimMarkovJointMeasure_def, Measure.prod_apply hE, markovSignMeasure_def,
      lintegral_map Measurable.of_discrete (markovPathFromInnovations_measurable _)]
    refine lintegral_congr fun sf ↦ ?_
    let s := markovPathFromInnovations sf
    let σ : Fin (2 * m) → ℝ := fun j ↦
      if hj : j.val % 2 = 0 then signVal (s ⟨j.val, by omega⟩) else 1
    let mulSign : (Fin (2 * m) → ℝ) → (Fin (2 * m) → ℝ) := fun W' j ↦ σ j * W' j
    have hm_ms : Measurable mulSign :=
      measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j)
    have hms_eq : μ_W.map mulSign = μ_W := by
      dsimp [μ_W, mulSign]
      rw [Measure.pi_map_pi (f := fun j (w : ℝ) ↦ σ j * w)
        (fun j ↦ (measurable_const.mul measurable_id').aemeasurable)]
      congr 1; ext j
      have hsq : σ j ^ 2 = 1 := by dsimp [σ]; split_ifs <;> [exact signVal_sq _; norm_num]
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp [hsq]
    have hpre_eq : Prod.mk sf ⁻¹' (unTwist ⁻¹' E) = mulSign ⁻¹' (Prod.mk s ⁻¹' E) := rfl
    rw [hpre_eq, ← Measure.map_apply hm_ms (hE.preimage measurable_prodMk_left), hms_eq]
  have hB := ((measurePreserving_arrowProdEquivProdArrow Bool Bool (Fin m)
    (fun _ ↦ boolBernoulli δ) (fun _ ↦ boolBernoulli δ)).symm).comp
    (measurePreserving_splitEvenOdd (boolBernoulli δ) m)
  have hsplitW := measurePreserving_splitEvenOdd (gaussianReal 0 1) m
  have hpairBW := (measurePreserving_arrowProdEquivProdArrow (Bool × Bool) ℝ (Fin m)
    (fun _ ↦ (boolBernoulli δ).prod (boolBernoulli δ)) (fun _ ↦ gaussianReal 0 1)).symm
  have hstep1 : MeasurePreserving
      (Prod.map (Prod.map id
          (⇑(MeasurableEquiv.arrowProdEquivProdArrow Bool Bool (Fin m)).symm ∘
            fun g : Fin (2 * m) → Bool ↦ (fun i : Fin m ↦ g ⟨2 * i.val, by omega⟩,
              fun i : Fin m ↦ g ⟨2 * i.val + 1, by omega⟩)))
        (fun g : Fin (2 * m) → ℝ ↦ (fun i : Fin m ↦ g ⟨2 * i.val, by omega⟩,
          fun i : Fin m ↦ g ⟨2 * i.val + 1, by omega⟩)))
      (μ_in.prod μ_W)
      (((boolBernoulli (1 / 2)).prod
          (Measure.pi fun _ : Fin m ↦ (boolBernoulli δ).prod (boolBernoulli δ))).prod
        ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))) := by
    dsimp [μ_in]; rw [markovInnovationMeasure_def]
    exact ((MeasurePreserving.id (boolBernoulli (1 / 2))).prod hB).prod hsplitW
  let μA := boolBernoulli (1 / 2)
  let μB := Measure.pi fun _ : Fin m ↦ (boolBernoulli δ).prod (boolBernoulli δ)
  let μC := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have hassoc : (((μA.prod μB).prod (μC.prod μC)).map MeasurableEquiv.prodAssoc).map
      (Prod.map id MeasurableEquiv.prodAssoc.symm) = μA.prod ((μB.prod μC).prod μC) := by
    rw [Measure.prodAssoc_prod,
      ← Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodAssoc.symm.measurable,
      Measure.map_id, ← Measure.prodAssoc_prod (μ := μB) (ν := μC) (τ := μC),
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id]
  let packRaw : ((Bool × (Fin (2 * m) → Bool)) × (Fin (2 * m) → ℝ)) →
      Bool × (Fin m → (Bool × Bool) × ℝ) × (Fin m → ℝ) := fun sfW ↦
    (sfW.1.1,
      (fun i ↦ ((sfW.1.2 ⟨2 * i.val, by omega⟩, sfW.1.2 ⟨2 * i.val + 1, by omega⟩),
        sfW.2 ⟨2 * i.val, by omega⟩),
      fun i ↦ sfW.2 ⟨2 * i.val + 1, by omega⟩))
  have hm_pack : Measurable packRaw :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun i ↦
          ((((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))).prodMk
            ((measurable_pi_apply _).comp measurable_snd))).prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_snd))
  have hpack_eq : (μ_in.prod μ_W).map packRaw =
      μA.prod ((Measure.pi fun _ : Fin m ↦ blockInputLaw δ).prod μC) := by
    have hfn : packRaw = Prod.map id (Prod.map
        (⇑(MeasurableEquiv.arrowProdEquivProdArrow (Bool × Bool) ℝ (Fin m)).symm) id) ∘
        Prod.map id MeasurableEquiv.prodAssoc.symm ∘
        ⇑MeasurableEquiv.prodAssoc ∘
        Prod.map (Prod.map id
          (⇑(MeasurableEquiv.arrowProdEquivProdArrow Bool Bool (Fin m)).symm ∘
            fun g : Fin (2 * m) → Bool ↦ (fun i : Fin m ↦ g ⟨2 * i.val, by omega⟩,
              fun i : Fin m ↦ g ⟨2 * i.val + 1, by omega⟩)))
          (fun g : Fin (2 * m) → ℝ ↦ (fun i : Fin m ↦ g ⟨2 * i.val, by omega⟩,
            fun i : Fin m ↦ g ⟨2 * i.val + 1, by omega⟩)) := by
      ext sfW : 1
      simp [packRaw, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        MeasurableEquiv.prodAssoc, Equiv.prodAssoc]
    have hm1 := hstep1.measurable
    have hm2 := (MeasurableEquiv.prodAssoc (α := Bool)
      (β := Fin m → Bool × Bool) (γ := (Fin m → ℝ) × (Fin m → ℝ))).measurable
    have hm3 : Measurable (Prod.map (id : Bool → Bool) (MeasurableEquiv.prodAssoc
        (α := Fin m → Bool × Bool) (β := Fin m → ℝ) (γ := Fin m → ℝ)).symm) :=
      measurable_id.prodMap MeasurableEquiv.prodAssoc.symm.measurable
    have hm4 : Measurable (Prod.map (id : Bool → Bool) (Prod.map
        (⇑(MeasurableEquiv.arrowProdEquivProdArrow (Bool × Bool) ℝ (Fin m)).symm)
        (id : (Fin m → ℝ) → (Fin m → ℝ)))) :=
      measurable_id.prodMap (hpairBW.measurable.prodMap measurable_id)
    rw [hfn, ← Measure.map_map hm4 (hm3.comp (hm2.comp hm1)),
      ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, hstep1.map_eq, hassoc,
      ← Measure.map_prod_map _ _ measurable_id (hpairBW.measurable.prodMap measurable_id),
      Measure.map_id, ← Measure.map_prod_map _ _ hpairBW.measurable measurable_id,
      hpairBW.map_eq, Measure.map_id]; rfl
  let mapBlocks : (Bool × (Fin m → (Bool × Bool) × ℝ) × (Fin m → ℝ)) →
      Bool × (Fin m → Bool × ℝ) × (Fin m → ℝ) :=
    Prod.map id (Prod.map (fun g i ↦ blockMap t (g i)) id)
  have hm_blk_pi : Measurable (fun (g : Fin m → (Bool × Bool) × ℝ) (i : Fin m) ↦
      blockMap t (g i)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_blockMap t).comp (measurable_pi_apply i)
  have hm_blocks : Measurable mapBlocks :=
    measurable_id.prodMap (hm_blk_pi.prodMap measurable_id)
  have hmid_eq : ((μ_in.prod μ_W).map packRaw).map mapBlocks =
      μA.prod ((Measure.pi fun _ : Fin m ↦ blockLaw δ t).prod μC) := by
    have hpi_blk : (Measure.pi fun _ : Fin m ↦ blockInputLaw δ).map
        (fun g i ↦ blockMap t (g i)) = Measure.pi fun _ : Fin m ↦ blockLaw δ t :=
      Measure.pi_map_pi (f := fun _ ↦ blockMap t) (fun _ ↦ (measurable_blockMap t).aemeasurable)
    rw [hpack_eq]; dsimp [mapBlocks]
    rw [← Measure.map_prod_map _ _ measurable_id (hm_blk_pi.prodMap measurable_id),
      Measure.map_id, ← Measure.map_prod_map _ _ hm_blk_pi measurable_id,
      Measure.map_id, hpi_blk]
  have hpt : genieFlipSample m t ∘ unTwist =
      reconstructGenie m t ∘ mapBlocks ∘ packRaw := by
    ext ⟨⟨s₀, f⟩, W'⟩ : 1
    have he_eq := evenSigns_markovPathFromInnovations (s₀, f)
    refine Prod.ext he_eq (funext fun j ↦ ?_)
    change oneDimMarkovSample t (unTwist ((s₀, f), W')) j =
      (reconstructGenie m t (mapBlocks (packRaw ((s₀, f), W')))).2 j
    rw [oneDimMarkovSample_def]
    dsimp only [unTwist, reconstructGenie, mapBlocks, packRaw, blockMap, Prod.map, id_eq]
    split_ifs with hj
    · have hk : (⟨2 * (j.val / 2), by omega⟩ : Fin (2 * m + 1)) = j.castSucc := by
        ext; dsimp; omega
      have hji : (⟨2 * (j.val / 2), by omega⟩ : Fin (2 * m)) = j := by ext; dsimp; omega
      have hek : markovPathFromInnovations (s₀, fun i : Fin m ↦
          xor (f ⟨2 * i.val, by omega⟩) (f ⟨2 * i.val + 1, by omega⟩)) ⟨j.val / 2, by omega⟩ =
          markovPathFromInnovations (s₀, f) j.castSucc := by
        rw [← he_eq, evenSigns_apply, hk]
      have hcs : (⟨j.val, by omega⟩ : Fin (2 * m + 1)) = j.castSucc := rfl
      rw [hek, hji, hcs, markovPathFromInnovations_succ, signVal_xor]; ring
    · have hk1 : (⟨2 * (j.val / 2 + 1), by omega⟩ : Fin (2 * m + 1)) = j.succ := by
        ext; dsimp [Fin.val_succ]; omega
      have hji1 : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin (2 * m)) = j := by ext; dsimp; omega
      have hek1 : markovPathFromInnovations (s₀, fun i : Fin m ↦
          xor (f ⟨2 * i.val, by omega⟩) (f ⟨2 * i.val + 1, by omega⟩)) ⟨j.val / 2 + 1, by omega⟩ =
          markovPathFromInnovations (s₀, f) j.succ := by
        rw [← he_eq, evenSigns_apply, hk1]
      rw [hek1, hji1, one_mul]
  rw [genieFlipMeasure_def, ← hunTwist_map,
    Measure.map_map (measurable_genieFlipSample m t) hm_unTwist, hpt,
    ← Measure.map_map (measurable_reconstructGenie m t) (hm_blocks.comp hm_pack),
    ← Measure.map_map hm_blocks hm_pack, hmid_eq]

/-! #### Chi-square and KL bound for `blockLaw` -/

private noncomputable def blockPDF (δ t : ℝ) (gx : Bool × ℝ) : ℝ :=
  if gx.1 then δ * (1 - δ) * (gaussianPDFReal t 1 gx.2 + gaussianPDFReal (-t) 1 gx.2)
  else (1 - δ) ^ 2 * gaussianPDFReal t 1 gx.2 + δ ^ 2 * gaussianPDFReal (-t) 1 gx.2

private lemma measurable_blockPDF (δ t : ℝ) : Measurable (blockPDF δ t) := by
  unfold blockPDF
  exact Measurable.ite (measurable_fst (measurableSet_singleton true))
    (measurable_const.mul (((measurable_gaussianPDFReal t 1).comp measurable_snd).add
      ((measurable_gaussianPDFReal (-t) 1).comp measurable_snd)))
    (((measurable_const.mul ((measurable_gaussianPDFReal t 1).comp measurable_snd))).add
      (measurable_const.mul ((measurable_gaussianPDFReal (-t) 1).comp measurable_snd)))

private lemma blockPDF_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (t : ℝ) (gx : Bool × ℝ) :
    0 ≤ blockPDF δ t gx := by
  unfold blockPDF
  have hp := gaussianPDFReal_nonneg t 1 gx.2
  have hm := gaussianPDFReal_nonneg (-t) 1 gx.2
  split_ifs
  · exact mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (add_nonneg hp hm)
  · positivity

private lemma blockPDF_half_eq (t : ℝ) (gx : Bool × ℝ) :
    blockPDF (1 / 2) t gx = (1 / 4) * (gaussianPDFReal t 1 gx.2 + gaussianPDFReal (-t) 1 gx.2) := by
  unfold blockPDF; split_ifs <;> ring

private lemma blockPDF_half_pos (t : ℝ) (gx : Bool × ℝ) : 0 < blockPDF (1 / 2) t gx := by
  rw [blockPDF_half_eq]
  linarith [gaussianPDFReal_pos t 1 gx.2 one_ne_zero, gaussianPDFReal_pos (-t) 1 gx.2 one_ne_zero]

private lemma blockLaw_eq_withDensity {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (t : ℝ) :
    blockLaw δ t =
      (Measure.count.prod volume).withDensity (fun gx ↦ ENNReal.ofReal (blockPDF δ t gx)) := by
  ext S hS
  rw [blockLaw, Measure.map_apply (measurable_blockMap t) hS, blockInputLaw,
    Measure.prod_apply (hS.preimage (measurable_blockMap t)), lintegral_fintype,
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_prod _ ((measurable_blockPDF δ t).ennreal_ofReal.indicator hS).aemeasurable,
    lintegral_fintype, Fintype.sum_bool]
  simp only [Measure.count_singleton, mul_one]
  have hw : ∀ (b₀ b₁ : Bool),
      (gaussianReal 0 1) (Prod.mk (b₀, b₁) ⁻¹' (blockMap t ⁻¹' S)) =
        ∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal (gaussianPDFReal (-t * signVal b₀) 1 gx.2))
          (xor b₀ b₁, x) ∂volume := fun b₀ b₁ ↦ by
    have hpre : Prod.mk (b₀, b₁) ⁻¹' (blockMap t ⁻¹' S) =
        ((-t * signVal b₀) + ·) ⁻¹' (Prod.mk (xor b₀ b₁) ⁻¹' S) := rfl
    have hm_fib : MeasurableSet (Prod.mk (xor b₀ b₁) ⁻¹' S) := hS.preimage measurable_prodMk_left
    rw [hpre, ← Measure.map_apply (measurable_const_add _) hm_fib, gaussianReal_map_const_add,
      zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ hm_fib,
      ← lintegral_indicator hm_fib]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (xor b₀ b₁, x) ∈ S <;> simp [hx, gaussianPDF]
  have hpair : ∀ (b₀ b₁ : Bool),
      ((boolBernoulli δ).prod (boolBernoulli δ)) {(b₀, b₁)} =
        ENNReal.ofReal ((if b₀ then δ else 1 - δ) * (if b₁ then δ else 1 - δ)) := fun b₀ b₁ ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      ← ofReal_measureReal (measure_ne_top _ {b₀}), ← ofReal_measureReal (measure_ne_top _ {b₁})]
    cases b₀ <;> cases b₁ <;>
      simp [boolBernoulli_true_real h0 h1, boolBernoulli_false_real h0 h1,
        ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (sub_nonneg.mpr h1)]
  simp only [hw, hpair, Bool.xor_self, Bool.true_xor, Bool.false_xor, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, signVal_true, signVal_false, mul_one, mul_neg, neg_neg]
  have hm_ind : ∀ (c : ℝ) (g : Bool) (μ : ℝ),
      Measurable (fun x : ℝ ↦ S.indicator (fun gx ↦ ENNReal.ofReal (c * gaussianPDFReal μ 1 gx.2))
        (g, x)) := fun c g μ ↦
    (((measurable_const.mul ((measurable_gaussianPDFReal μ 1).comp measurable_snd))
      |>.ennreal_ofReal.indicator hS).comp measurable_prodMk_left)
  have hmul_int : ∀ (c : ℝ) (hc : 0 ≤ c) (g : Bool) (μ : ℝ),
      (∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal (gaussianPDFReal μ 1 gx.2)) (g, x) ∂volume) *
          ENNReal.ofReal c =
        ∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal (c * gaussianPDFReal μ 1 gx.2)) (g, x)
          ∂volume := fun c hc g μ ↦ by
    have hm1 : Measurable (fun x : ℝ ↦
        S.indicator (fun gx ↦ ENNReal.ofReal (gaussianPDFReal μ 1 gx.2)) (g, x)) :=
      ((((measurable_gaussianPDFReal μ 1).comp measurable_snd).ennreal_ofReal.indicator hS).comp
        measurable_prodMk_left)
    rw [← lintegral_mul_const _ hm1]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (g, x) ∈ S <;>
      simp [hx, mul_comm _ (ENNReal.ofReal c), ENNReal.ofReal_mul hc]
  rw [hmul_int _ (mul_nonneg h0 h0), hmul_int _ (mul_nonneg h0 (sub_nonneg.mpr h1)),
    hmul_int _ (mul_nonneg (sub_nonneg.mpr h1) h0),
    hmul_int _ (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1))]
  have htrue : (∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal
          (δ * (1 - δ) * gaussianPDFReal (-t) 1 gx.2)) (true, x) ∂volume) +
        (∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal
          ((1 - δ) * δ * gaussianPDFReal t 1 gx.2)) (true, x) ∂volume) =
      ∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal (blockPDF δ t gx)) (true, x) ∂volume := by
    rw [← lintegral_add_left (hm_ind (δ * (1 - δ)) true (-t))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (true, x) ∈ S
    · simp only [Set.indicator_of_mem hx, blockPDF, ↓reduceIte, ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (gaussianPDFReal_nonneg _ _ _))
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) h0) (gaussianPDFReal_nonneg _ _ _))]
      congr 1; ring
    · simp [hx]
  have hfalse : (∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal
          (δ * δ * gaussianPDFReal (-t) 1 gx.2)) (false, x) ∂volume) +
        (∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal
          ((1 - δ) * (1 - δ) * gaussianPDFReal t 1 gx.2)) (false, x) ∂volume) =
      ∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal (blockPDF δ t gx)) (false, x) ∂volume := by
    rw [← lintegral_add_left (hm_ind (δ * δ) false (-t))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (false, x) ∈ S
    · simp only [Set.indicator_of_mem hx, blockPDF, Bool.false_eq_true, ite_false,
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h0 h0) (gaussianPDFReal_nonneg _ _ _))
          (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1))
            (gaussianPDFReal_nonneg _ _ _))]
      congr 1; ring
    · simp [hx]
  calc ((∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal (δ * δ * gaussianPDFReal (-t) 1 gx.2))
            (false, x) ∂volume) +
          ∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal (δ * (1 - δ) * gaussianPDFReal (-t) 1 gx.2))
            (true, x) ∂volume) +
        ((∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal ((1 - δ) * δ * gaussianPDFReal t 1 gx.2))
            (true, x) ∂volume) +
          ∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal
            ((1 - δ) * (1 - δ) * gaussianPDFReal t 1 gx.2)) (false, x) ∂volume)
      = ((∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal (δ * (1 - δ) * gaussianPDFReal (-t) 1 gx.2))
            (true, x) ∂volume) +
          ∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal ((1 - δ) * δ * gaussianPDFReal t 1 gx.2))
            (true, x) ∂volume) +
        ((∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal (δ * δ * gaussianPDFReal (-t) 1 gx.2))
            (false, x) ∂volume) +
          ∫⁻ x, S.indicator (fun gx ↦ ENNReal.ofReal
            ((1 - δ) * (1 - δ) * gaussianPDFReal t 1 gx.2)) (false, x) ∂volume) := by ac_rfl
    _ = _ := by rw [htrue, hfalse]

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + 2 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  nlinarith [Real.exp_one_lt_three]

private lemma gaussianPDFReal_diff_sq_div_le (t x : ℝ) :
    (gaussianPDFReal t 1 x - gaussianPDFReal (-t) 1 x) ^ 2 /
        (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x) ≤
      (1 / 2) * gaussianPDFReal 0 1 x * (Real.exp (t * x) - Real.exp (-t * x)) ^ 2 := by
  have hp : gaussianPDFReal t 1 x =
      gaussianPDFReal 0 1 x * Real.exp (-t ^ 2 / 2) * Real.exp (t * x) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hm : gaussianPDFReal (-t) 1 x =
      gaussianPDFReal 0 1 x * Real.exp (-t ^ 2 / 2) * Real.exp (-t * x) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  set c := gaussianPDFReal 0 1 x * Real.exp (-t ^ 2 / 2)
  set a := Real.exp (t * x); set b := Real.exp (-t * x)
  have hab_pos : 0 < a + b := by dsimp [a, b]; positivity
  have hc_pos : 0 < c := mul_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (Real.exp_pos _)
  have hab_mul : a * b = 1 := by dsimp [a, b]; rw [← Real.exp_add]; simp
  have hab_ge2 : 2 ≤ a + b := by nlinarith [sq_nonneg (a - b)]
  have hc_le : c ≤ gaussianPDFReal 0 1 x :=
    mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 x)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  rw [hp, hm, show (c * a - c * b) ^ 2 / (c * a + c * b) =
    (c / (a + b)) * (a - b) ^ 2 by field_simp [hc_pos.ne', hab_pos.ne']]
  have hdiv_le : c / (a + b) ≤ (1 / 2) * gaussianPDFReal 0 1 x := by
    rw [div_le_iff₀ hab_pos]; nlinarith
  exact mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)

private lemma integral_exp_diff_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2) :
    ∫ x, (Real.exp (t * x) - Real.exp (-t * x)) ^ 2 ∂(gaussianReal 0 1) ≤ 8 * t ^ 2 := by
  have heq : (fun x : ℝ ↦ (Real.exp (t * x) - Real.exp (-t * x)) ^ 2) =
      fun x ↦ (Real.exp ((2 * t) * x) + Real.exp ((-2 * t) * x)) - 2 := by
    ext x
    have h1 : Real.exp (t * x) ^ 2 = Real.exp ((2 * t) * x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-t * x) ^ 2 = Real.exp ((-2 * t) * x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (t * x) * Real.exp (-t * x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hi1 : Integrable (fun x ↦ Real.exp ((2 * t) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (2 * t)
  have hi2 : Integrable (fun x ↦ Real.exp ((-2 * t) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-2 * t)
  have hmgf1 : ∫ x, Real.exp ((2 * t) * x) ∂(gaussianReal 0 1) = Real.exp (2 * t ^ 2) := by
    change mgf id (gaussianReal 0 1) (2 * t) = Real.exp (2 * t ^ 2)
    rw [mgf_id_gaussianReal]; simp; ring_nf
  have hmgf2 : ∫ x, Real.exp ((-2 * t) * x) ∂(gaussianReal 0 1) = Real.exp (2 * t ^ 2) := by
    change mgf id (gaussianReal 0 1) (-2 * t) = Real.exp (2 * t ^ 2)
    rw [mgf_id_gaussianReal]; simp; ring_nf
  have hint_sum : ∫ x, (Real.exp ((2 * t) * x) + Real.exp ((-2 * t) * x)) ∂(gaussianReal 0 1) =
      Real.exp (2 * t ^ 2) + Real.exp (2 * t ^ 2) :=
    (integral_add hi1 hi2).trans (by rw [hmgf1, hmgf2])
  have hint_sub := integral_sub (μ := gaussianReal 0 1)
    (f := fun x ↦ Real.exp ((2 * t) * x) + Real.exp ((-2 * t) * x)) (g := fun _ ↦ (2 : ℝ))
    (hi1.add hi2) (integrable_const 2)
  rw [heq, hint_sub, hint_sum, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have ht_sq : 2 * t ^ 2 ≤ 1 := by
    have hle := (sq_le_sq₀ ht0 (by positivity)).mpr ht1
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hle; linarith
  linarith [exp_le_one_add_two_mul (by positivity : 0 ≤ 2 * t ^ 2) ht_sq]

private lemma klDiv_blockLaw_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    klDiv (blockLaw (1 / 2 - ε) t) (blockLaw (1 / 2) t) ≤
      ENNReal.ofReal ((10 + 32 * t ^ 2) * ε ^ 2) := by
  let μ := blockLaw (1 / 2 - ε) t; let ν := blockLaw (1 / 2) t
  let ref : Measure (Bool × ℝ) := Measure.count.prod volume
  let r : Bool × ℝ → ℝ := fun gx ↦ blockPDF (1 / 2 - ε) t gx / blockPDF (1 / 2) t gx
  have hr_meas : Measurable r := (measurable_blockPDF _ t).div (measurable_blockPDF _ t)
  have hr_nn : ∀ gx, 0 ≤ r gx := fun gx ↦
    div_nonneg (blockPDF_nonneg (by linarith) (by linarith) t gx) (blockPDF_half_pos t gx).le
  have hμ_wd : μ = ν.withDensity (fun gx ↦ ENNReal.ofReal (r gx)) := by
    ext S hS
    rw [show μ = ref.withDensity (fun gx ↦ ENNReal.ofReal (blockPDF (1 / 2 - ε) t gx)) from
        blockLaw_eq_withDensity (by linarith) (by linarith) t,
      show ν = ref.withDensity (fun gx ↦ ENNReal.ofReal (blockPDF (1 / 2) t gx)) from
        blockLaw_eq_withDensity (by norm_num) (by norm_num) t,
      withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_indicator hS, ← lintegral_indicator hS,
      lintegral_withDensity_eq_lintegral_mul _
        (measurable_blockPDF (1 / 2) t).ennreal_ofReal (hr_meas.ennreal_ofReal.indicator hS)]
    refine lintegral_congr fun gx ↦ ?_
    by_cases hgx : gx ∈ S
    · simp only [Pi.mul_apply, Set.indicator_of_mem hgx,
        ← ENNReal.ofReal_mul (blockPDF_half_pos t gx).le]
      congr 1; dsimp [r]; exact (mul_div_cancel₀ _ (blockPDF_half_pos t gx).ne').symm
    · simp [hgx]
  have hμν : μ ≪ ν := hμ_wd ▸ withDensity_absolutelyContinuous ν _
  have hrn : μ.rnDeriv ν =ᵐ[ν] fun gx ↦ ENNReal.ofReal (r gx) := by
    conv_lhs => rw [hμ_wd]
    exact Measure.rnDeriv_withDensity ν hr_meas.ennreal_ofReal
  refine (klDiv_le_chiSqDiv μ ν).trans ?_
  rw [chiSqDiv_of_ac hμν]
  have hae' : (fun gx ↦ ENNReal.ofReal (((μ.rnDeriv ν gx).toReal - 1) ^ 2)) =ᵐ[ν]
      fun gx ↦ ENNReal.ofReal ((r gx - 1) ^ 2) := by
    filter_upwards [hrn] with gx hgx
    rw [hgx, ENNReal.toReal_ofReal (hr_nn gx)]
  have hg_meas : Measurable (fun gx ↦ ENNReal.ofReal ((r gx - 1) ^ 2)) :=
    ((hr_meas.sub measurable_const).pow_const 2).ennreal_ofReal
  rw [lintegral_congr_ae hae',
    show ν = ref.withDensity (fun gx ↦ ENNReal.ofReal (blockPDF (1 / 2) t gx)) from
      blockLaw_eq_withDensity (by norm_num) (by norm_num) t,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_blockPDF (1 / 2) t).ennreal_ofReal hg_meas]
  have hprod_split := lintegral_prod (μ := Measure.count) (ν := volume)
    (f := fun gx : Bool × ℝ ↦ ENNReal.ofReal (blockPDF (1 / 2) t gx) *
      ENNReal.ofReal ((r gx - 1) ^ 2))
    (((measurable_blockPDF (1 / 2) t).ennreal_ofReal.mul hg_meas).aemeasurable)
  change ∫⁻ gx, (ENNReal.ofReal (blockPDF (1 / 2) t gx) *
      ENNReal.ofReal ((r gx - 1) ^ 2)) ∂(Measure.count.prod volume) ≤ _
  rw [hprod_split, lintegral_fintype, Fintype.sum_bool]
  simp only [Measure.count_singleton, mul_one]
  have hint_pdf : ∀ μ0 : ℝ, ∫⁻ x, ENNReal.ofReal (gaussianPDFReal μ0 1 x) ∂volume = 1 :=
    fun μ0 ↦ lintegral_gaussianPDFReal_eq_one μ0 one_ne_zero
  have hm_sum_pdf : Measurable (fun x : ℝ ↦
      ENNReal.ofReal (gaussianPDFReal t 1 x) + ENNReal.ofReal (gaussianPDFReal (-t) 1 x)) :=
    (measurable_gaussianPDFReal t 1).ennreal_ofReal.add
      (measurable_gaussianPDFReal (-t) 1).ennreal_ofReal
  have hm_pdf_p : Measurable (fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal t 1 x)) :=
    (measurable_gaussianPDFReal t 1).ennreal_ofReal
  have h_true : (∫⁻ x, ENNReal.ofReal (blockPDF (1 / 2) t (true, x)) *
      ENNReal.ofReal ((r (true, x) - 1) ^ 2) ∂volume) ≤ ENNReal.ofReal (8 * ε ^ 4) := by
    have hpt : ∀ x : ℝ, ENNReal.ofReal (blockPDF (1 / 2) t (true, x)) *
        ENNReal.ofReal ((r (true, x) - 1) ^ 2) =
        ENNReal.ofReal (4 * ε ^ 4) *
          (ENNReal.ofReal (gaussianPDFReal t 1 x) + ENNReal.ofReal (gaussianPDFReal (-t) 1 x)) := by
      intro x
      have hpos := blockPDF_half_pos t (true, x)
      have hsum_pos : 0 < gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x := by
        linarith [gaussianPDFReal_pos t 1 x one_ne_zero, gaussianPDFReal_pos (-t) 1 x one_ne_zero]
      rw [← ENNReal.ofReal_mul hpos.le,
        ← ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [r, blockPDF]; field_simp [hsum_pos.ne']; ring
    simp_rw [hpt]
    rw [lintegral_const_mul _ hm_sum_pdf, lintegral_add_left hm_pdf_p,
      hint_pdf t, hint_pdf (-t), show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h_false : (∫⁻ x, ENNReal.ofReal (blockPDF (1 / 2) t (false, x)) *
      ENNReal.ofReal ((r (false, x) - 1) ^ 2) ∂volume) ≤
      ENNReal.ofReal (32 * t ^ 2 * ε ^ 2 + 16 * ε ^ 4) := by
    let f1 : ℝ → ℝ := fun x ↦ 4 * ε ^ 2 * gaussianPDFReal 0 1 x *
      (Real.exp (t * x) - Real.exp (-t * x)) ^ 2
    let f2 : ℝ → ℝ := fun x ↦ 8 * ε ^ 4 * (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x)
    have hpt_le : ∀ x : ℝ, ENNReal.ofReal (blockPDF (1 / 2) t (false, x)) *
        ENNReal.ofReal ((r (false, x) - 1) ^ 2) ≤
        ENNReal.ofReal (f1 x) + ENNReal.ofReal (f2 x) := fun x ↦ by
      have hpos := blockPDF_half_pos t (false, x)
      have hsum_pos : 0 < gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x := by
        linarith [gaussianPDFReal_pos t 1 x one_ne_zero, gaussianPDFReal_pos (-t) 1 x one_ne_zero]
      have hf1_nn : 0 ≤ f1 x :=
        mul_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 x)) (sq_nonneg _)
      rw [← ENNReal.ofReal_mul hpos.le,
        ← ENNReal.ofReal_add hf1_nn (mul_nonneg (by positivity) hsum_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb1 : blockPDF (1 / 2 - ε) t (false, x) =
          (1 / 2 + ε) ^ 2 * gaussianPDFReal t 1 x + (1 / 2 - ε) ^ 2 * gaussianPDFReal (-t) 1 x := by
        simp only [blockPDF, Bool.false_eq_true, ↓reduceIte]; ring
      have hb0 := blockPDF_half_eq t (false, x)
      have hid : blockPDF (1 / 2) t (false, x) * (r (false, x) - 1) ^ 2 =
          (ε * (gaussianPDFReal t 1 x - gaussianPDFReal (-t) 1 x) +
            ε ^ 2 * (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x)) ^ 2 /
          ((1 / 4) * (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x)) := by
        dsimp [r]; rw [hb1, hb0]; field_simp [hsum_pos.ne']; ring
      have hnum_le : (ε * (gaussianPDFReal t 1 x - gaussianPDFReal (-t) 1 x) +
            ε ^ 2 * (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x)) ^ 2 ≤
          2 * ε ^ 2 * (gaussianPDFReal t 1 x - gaussianPDFReal (-t) 1 x) ^ 2 +
            2 * ε ^ 4 * (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x) ^ 2 := by
        nlinarith [sq_nonneg (ε * (gaussianPDFReal t 1 x - gaussianPDFReal (-t) 1 x) -
          ε ^ 2 * (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x))]
      have hq := (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq
        (by field_simp [hsum_pos.ne']; ring :
          (2 * ε ^ 2 * (gaussianPDFReal t 1 x - gaussianPDFReal (-t) 1 x) ^ 2 +
              2 * ε ^ 4 * (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x) ^ 2) /
            ((1 / 4) * (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x)) =
          8 * ε ^ 2 * ((gaussianPDFReal t 1 x - gaussianPDFReal (-t) 1 x) ^ 2 /
              (gaussianPDFReal t 1 x + gaussianPDFReal (-t) 1 x)) + f2 x)
      rw [hid]; exact hq.trans (by
        dsimp [f1]; nlinarith [gaussianPDFReal_diff_sq_div_le t x, sq_nonneg ε])
    have hf1_int : ∫⁻ x, ENNReal.ofReal (f1 x) ∂volume ≤ ENNReal.ofReal (32 * t ^ 2 * ε ^ 2) := by
      have hg_eq : ∫⁻ x, ENNReal.ofReal (f1 x) ∂volume =
          ENNReal.ofReal (4 * ε ^ 2) *
            ∫⁻ x, ENNReal.ofReal ((Real.exp (t * x) - Real.exp (-t * x)) ^ 2)
              ∂(gaussianReal 0 1) := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
            (by fun_prop),
          ← lintegral_const_mul _ ((measurable_gaussianPDF 0 1).mul (by fun_prop))]
        refine lintegral_congr fun x ↦ ?_
        dsimp [f1, gaussianPDF]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hexp_int : Integrable (fun x ↦ (Real.exp (t * x) - Real.exp (-t * x)) ^ 2)
          (gaussianReal 0 1) := by
        have heq : (fun x : ℝ ↦ (Real.exp (t * x) - Real.exp (-t * x)) ^ 2) =
            fun x ↦ (Real.exp ((2 * t) * x) + Real.exp ((-2 * t) * x)) - 2 := by
          ext x
          have h1 : Real.exp (t * x) ^ 2 = Real.exp ((2 * t) * x) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have h2 : Real.exp (-t * x) ^ 2 = Real.exp ((-2 * t) * x) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have h3 : Real.exp (t * x) * Real.exp (-t * x) = 1 := by rw [← Real.exp_add]; simp
          nlinarith
        rw [heq]
        exact ((integrable_exp_mul_gaussianReal (2 * t)).add
          (integrable_exp_mul_gaussianReal (-2 * t))).sub (integrable_const 2)
      rw [hg_eq, ← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [integral_exp_diff_sq_le ht0 ht1, sq_nonneg ε])
    have hf2_int : ∫⁻ x, ENNReal.ofReal (f2 x) ∂volume = ENNReal.ofReal (16 * ε ^ 4) := by
      have hsplit : ∀ x, ENNReal.ofReal (f2 x) = ENNReal.ofReal (8 * ε ^ 4) *
          (ENNReal.ofReal (gaussianPDFReal t 1 x) + ENNReal.ofReal (gaussianPDFReal (-t) 1 x)) := by
        intro x; dsimp [f2]
        rw [← ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _),
          ← ENNReal.ofReal_mul (by positivity)]
      simp_rw [hsplit]
      rw [lintegral_const_mul _ hm_sum_pdf, lintegral_add_left hm_pdf_p,
        hint_pdf t, hint_pdf (-t), show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hf1_meas : Measurable (fun x ↦ ENNReal.ofReal (f1 x)) := by
      dsimp [f1]; fun_prop
    calc (∫⁻ x, ENNReal.ofReal (blockPDF (1 / 2) t (false, x)) *
            ENNReal.ofReal ((r (false, x) - 1) ^ 2) ∂volume)
        ≤ ∫⁻ x, (ENNReal.ofReal (f1 x) + ENNReal.ofReal (f2 x)) ∂volume := lintegral_mono hpt_le
      _ = (∫⁻ x, ENNReal.ofReal (f1 x) ∂volume) + ∫⁻ x, ENNReal.ofReal (f2 x) ∂volume :=
          lintegral_add_left hf1_meas _
      _ ≤ ENNReal.ofReal (32 * t ^ 2 * ε ^ 2) + ENNReal.ofReal (16 * ε ^ 4) := by
          rw [hf2_int]; gcongr
      _ = ENNReal.ofReal (32 * t ^ 2 * ε ^ 2 + 16 * ε ^ 4) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  calc (∫⁻ x, ENNReal.ofReal (blockPDF (1 / 2) t (true, x)) *
          ENNReal.ofReal ((r (true, x) - 1) ^ 2) ∂volume) +
        (∫⁻ x, ENNReal.ofReal (blockPDF (1 / 2) t (false, x)) *
          ENNReal.ofReal ((r (false, x) - 1) ^ 2) ∂volume)
      ≤ ENNReal.ofReal (8 * ε ^ 4) + ENNReal.ofReal (32 * t ^ 2 * ε ^ 2 + 16 * ε ^ 4) :=
        add_le_add h_true h_false
    _ = ENNReal.ofReal (24 * ε ^ 4 + 32 * t ^ 2 * ε ^ 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm.trans (by congr 1; ring)
    _ ≤ ENNReal.ofReal ((10 + 32 * t ^ 2) * ε ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hε_sq : ε ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith [sq_nonneg ε]

/-- Total variation upper bound for the genie-aided flip estimation channel between `δ = 1 / 2 - ε`
and `δ = 1 / 2` when `0 ≤ t ≤ 1 / √2` and `0 ≤ ε ≤ 1 / 2`. -/
theorem lem14_tv_bound_flip_estimation {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    totalVariationProb (genieFlipMeasure m (1 / 2 - ε) t) (genieFlipMeasure m (1 / 2) t) ≤
      Real.sqrt ((5 / 2) * (2 * (m : ℝ))) * ε +
        Real.sqrt (8 * (2 * (m : ℝ))) * t * ε := by
  have _ := hm
  have hkl : klDiv (genieFlipMeasure m (1 / 2 - ε) t) (genieFlipMeasure m (1 / 2) t) ≤
      ENNReal.ofReal ((5 * (2 * (m : ℝ)) + 16 * (2 * (m : ℝ)) * t ^ 2) * ε ^ 2) := by
    rw [genieFlipMeasure_eq_map_reconstruct, genieFlipMeasure_eq_map_reconstruct]
    refine (InformationTheory.klDiv_map_le _ _ (measurable_reconstructGenie m t)).trans ?_
    rw [TauCeti.klDiv_prod_prod, klDiv_self, zero_add, TauCeti.klDiv_prod_prod, klDiv_self,
      add_zero]
    refine (klDiv_pi_le_sum _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ klDiv_blockLaw_le ht0 ht1 hε0 hε1).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by congr 1; ring)
  have hfin : klDiv (genieFlipMeasure m (1 / 2 - ε) t) (genieFlipMeasure m (1 / 2) t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hreal : (klDiv (genieFlipMeasure m (1 / 2 - ε) t) (genieFlipMeasure m (1 / 2) t)).toReal ≤
      (5 * (2 * (m : ℝ)) + 16 * (2 * (m : ℝ)) * t ^ 2) * ε ^ 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine (totalVariationProb_le_sqrt_klDiv _ _ hfin).trans ?_
  set A : ℝ := (5 / 2) * (2 * (m : ℝ)) * ε ^ 2
  set B : ℝ := 8 * (2 * (m : ℝ)) * t ^ 2 * ε ^ 2
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hsubadd : Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      (by
        rw [Real.sq_sqrt (add_nonneg hA0 hB0), add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
        linarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)])
  have hA_eq : Real.sqrt A = Real.sqrt ((5 / 2) * (2 * (m : ℝ))) * ε := by
    dsimp [A]; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε0]
  have hB_eq : Real.sqrt B = Real.sqrt (8 * (2 * (m : ℝ))) * t * ε := by
    dsimp [B]
    rw [show 8 * (2 * (m : ℝ)) * t ^ 2 * ε ^ 2 = (8 * (2 * (m : ℝ))) * (t * ε) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg ht0 hε0), mul_assoc]
  exact (Real.sqrt_le_sqrt (by dsimp [A, B]; linarith)).trans
    (hsubadd.trans_eq (by rw [hA_eq, hB_eq]))

end GenieTVBound

/-! ### 2. Minimax Lower Bound for Flip Probability Estimation -/

section ImpossibilityLowerBound

/-- Information-theoretic minimax lower bound for estimating the Markov flip probability `δ` over
all randomized Markov-kernel estimators `κ : Kernel (Fin (2 * m) → ℝ) ℝ` when `0 ≤ t ≤ 1 / √2`. -/
theorem prop5_impossibility_flip_estimation {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2) :
    ENNReal.ofReal (1 / (32 * Real.sqrt (2 * (m : ℝ)))) ≤
      ⨅ (κ : Kernel (Fin (2 * m) → ℝ) ℝ) (_ : IsMarkovKernel κ),
        ⨆ δ ∈ Set.Icc (0 : ℝ) 1,
          ∫⁻ u, ∫⁻ y, ENNReal.ofReal |δ - y| ∂(κ u) ∂(oneDimMarkovMeasure (2 * m) δ t) := by
  refine le_iInf fun κ ↦ le_iInf fun _ ↦ ?_
  set n : ℝ := 2 * (m : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; linarith
  have hn_pos : 0 < n := by linarith
  set ε : ℝ := 1 / (8 * Real.sqrt n)
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
    linarith
  let δ₀ : ℝ := 1 / 2; let δ₁ : ℝ := 1 / 2 - ε
  have hδ₀_mem : δ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ₁_mem : δ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [δ₁]; linarith, by dsimp [δ₁]; linarith⟩
  let Q₀ : Measure ℝ := κ ∘ₘ oneDimMarkovMeasure (2 * m) δ₀ t
  let Q₁ : Measure ℝ := κ ∘ₘ oneDimMarkovMeasure (2 * m) δ₁ t
  have hQ_tv : totalVariationProb Q₁ Q₀ ≤ 1 / 2 := by
    let π₂ : Kernel ((Fin (m + 1) → Bool) × (Fin (2 * m) → ℝ)) (Fin (2 * m) → ℝ) :=
      Kernel.deterministic Prod.snd measurable_snd
    have hcomp_eq : ∀ δ : ℝ, κ ∘ₘ oneDimMarkovMeasure (2 * m) δ t =
        (κ ∘ₖ π₂) ∘ₘ genieFlipMeasure m δ t := fun δ ↦ by
      rw [← genieFlipMeasure_map_snd, ← Measure.deterministic_comp_eq_map measurable_snd,
        Measure.comp_assoc]
    rw [show Q₁ = (κ ∘ₖ π₂) ∘ₘ genieFlipMeasure m δ₁ t from hcomp_eq δ₁,
      show Q₀ = (κ ∘ₖ π₂) ∘ₘ genieFlipMeasure m δ₀ t from hcomp_eq δ₀]
    refine (totalVariationProb_comp_le _ _ (κ ∘ₖ π₂)).trans
      ((lem14_tv_bound_flip_estimation hm ht0 ht1 hε0 hε1).trans ?_)
    have hs5 : Real.sqrt ((5 / 2) * n) = Real.sqrt (5 / 2) * Real.sqrt n :=
      Real.sqrt_mul (by positivity) n
    have hs8 : Real.sqrt (8 * n) * t ≤ 2 * Real.sqrt n := by
      rw [Real.sqrt_mul (by positivity) n, show Real.sqrt 8 * Real.sqrt n * t =
        (Real.sqrt 8 * t) * Real.sqrt n by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg n)
      calc Real.sqrt 8 * t ≤ Real.sqrt 8 * (1 / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left ht1 (Real.sqrt_nonneg 8)
        _ = Real.sqrt (8 / 2) := by
            rw [mul_one_div, ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 8)]
        _ = 2 := by rw [show (8 : ℝ) / 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hs5_le : Real.sqrt (5 / 2) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hprod_n : Real.sqrt n * ε = 1 / 8 := by
      dsimp [ε]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    calc Real.sqrt ((5 / 2) * n) * ε + Real.sqrt (8 * n) * t * ε
        ≤ (2 * Real.sqrt n) * ε + (2 * Real.sqrt n) * ε := by
          rw [hs5]
          exact add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hs5_le (Real.sqrt_nonneg n)) hε0)
            (mul_le_mul_of_nonneg_right hs8 hε0)
      _ = 4 * (Real.sqrt n * ε) := by ring
      _ = 1 / 2 := by rw [hprod_n]; norm_num
  have hR_eq : ∀ δ : ℝ,
      (∫⁻ u, ∫⁻ y, ENNReal.ofReal |δ - y| ∂(κ u) ∂(oneDimMarkovMeasure (2 * m) δ t)) =
        ∫⁻ y, ENNReal.ofReal |δ - y| ∂(κ ∘ₘ oneDimMarkovMeasure (2 * m) δ t) := fun δ ↦
    (Measure.lintegral_bind κ.aemeasurable
      (continuous_abs.measurable.comp
        (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable).symm
  let hhahn := isHahnDecomposition_rnDeriv Q₁ Q₀
  let s : Set ℝ := {y | Q₁.rnDeriv (Q₁ + Q₀) y ≤ Q₀.rnDeriv (Q₁ + Q₀) y}
  have hs : MeasurableSet s := hhahn.measurableSet
  have hsum_ge : ENNReal.ofReal (ε / 2) ≤
      (∫⁻ y, ENNReal.ofReal |δ₀ - y| ∂Q₀) + ∫⁻ y, ENNReal.ofReal |δ₁ - y| ∂Q₁ := by
    have htri : ∀ y : ℝ, ENNReal.ofReal ε ≤
        ENNReal.ofReal |δ₀ - y| + ENNReal.ofReal |δ₁ - y| := fun y ↦ by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd : δ₀ - δ₁ = ε := by dsimp [δ₀, δ₁]; ring
      have h0 := le_abs_self (δ₀ - δ₁)
      have h1 := abs_sub_le δ₀ y δ₁
      have h2 := abs_sub_comm δ₁ y
      linarith
    rw [← lintegral_add_compl _ hs, ← lintegral_add_compl (μ := Q₁) _ hs]
    have hon_s : ENNReal.ofReal ε * Q₁ s ≤
        (∫⁻ y in s, ENNReal.ofReal |δ₀ - y| ∂Q₀) + ∫⁻ y in s, ENNReal.ofReal |δ₁ - y| ∂Q₁ := by
      calc ENNReal.ofReal ε * Q₁ s
          = ∫⁻ _ in s, ENNReal.ofReal ε ∂Q₁ := by simp
        _ ≤ ∫⁻ y in s, (ENNReal.ofReal |δ₀ - y| + ENNReal.ofReal |δ₁ - y|) ∂Q₁ :=
            lintegral_mono htri
        _ = (∫⁻ y in s, ENNReal.ofReal |δ₀ - y| ∂Q₁) +
              ∫⁻ y in s, ENNReal.ofReal |δ₁ - y| ∂Q₁ :=
            lintegral_add_left
              ((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal)
              _
        _ ≤ (∫⁻ y in s, ENNReal.ofReal |δ₀ - y| ∂Q₀) +
              ∫⁻ y in s, ENNReal.ofReal |δ₁ - y| ∂Q₁ :=
            add_le_add (lintegral_mono' hhahn.le_on le_rfl) le_rfl
    have hon_sc : ENNReal.ofReal ε * Q₀ sᶜ ≤
        (∫⁻ y in sᶜ, ENNReal.ofReal |δ₀ - y| ∂Q₀) + ∫⁻ y in sᶜ, ENNReal.ofReal |δ₁ - y| ∂Q₁ := by
      calc ENNReal.ofReal ε * Q₀ sᶜ
          = ∫⁻ _ in sᶜ, ENNReal.ofReal ε ∂Q₀ := by simp
        _ ≤ ∫⁻ y in sᶜ, (ENNReal.ofReal |δ₀ - y| + ENNReal.ofReal |δ₁ - y|) ∂Q₀ :=
            lintegral_mono htri
        _ = (∫⁻ y in sᶜ, ENNReal.ofReal |δ₀ - y| ∂Q₀) +
              ∫⁻ y in sᶜ, ENNReal.ofReal |δ₁ - y| ∂Q₀ :=
            lintegral_add_left
              ((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal)
              _
        _ ≤ (∫⁻ y in sᶜ, ENNReal.ofReal |δ₀ - y| ∂Q₀) +
              ∫⁻ y in sᶜ, ENNReal.ofReal |δ₁ - y| ∂Q₁ :=
            add_le_add le_rfl (lintegral_mono' hhahn.ge_on_compl le_rfl)
    have hmass_ge : ENNReal.ofReal (1 / 2) ≤ Q₁ s + Q₀ sᶜ := by
      have hhalf := hetvDist_half_of_hahn Q₁ Q₀ hhahn
      have hge : Q₀ sᶜ ≤ Q₁ sᶜ := by
        simpa [Measure.restrict_apply_univ] using hhahn.ge_on_compl .univ
      have hreal : 1 / 2 ≤ (Q₁ s + Q₀ sᶜ).toReal := by
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        have h1s := probReal_compl_eq_one_sub (μ := Q₁) hs
        have htr := congrArg ENNReal.toReal hhalf
        rw [ENNReal.toReal_sub_of_le hge (measure_ne_top _ _), ENNReal.toReal_div,
          ENNReal.toReal_ofNat] at htr
        change Q₁.real sᶜ - Q₀.real sᶜ = tvDist Q₁ Q₀ / 2 at htr
        change Q₁.real sᶜ = 1 - Q₁.real s at h1s
        change (1 / 2 : ℝ) ≤ Q₁.real s + Q₀.real sᶜ
        rw [totalVariationProb_def] at hQ_tv
        linarith
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (by finiteness))
    calc ENNReal.ofReal (ε / 2)
        = ENNReal.ofReal ε * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul hε0]; congr 1; ring
      _ ≤ ENNReal.ofReal ε * (Q₁ s + Q₀ sᶜ) := mul_le_mul_right hmass_ge _
      _ = ENNReal.ofReal ε * Q₁ s + ENNReal.ofReal ε * Q₀ sᶜ := mul_add _ _ _
      _ ≤ ((∫⁻ y in s, ENNReal.ofReal |δ₀ - y| ∂Q₀) +
            ∫⁻ y in s, ENNReal.ofReal |δ₁ - y| ∂Q₁) +
          ((∫⁻ y in sᶜ, ENNReal.ofReal |δ₀ - y| ∂Q₀) +
            ∫⁻ y in sᶜ, ENNReal.ofReal |δ₁ - y| ∂Q₁) := add_le_add hon_s hon_sc
      _ = _ := by ac_rfl
  let gRisk : ℝ → ℝ≥0∞ := fun δ ↦
    ∫⁻ u, ∫⁻ y, ENNReal.ofReal |δ - y| ∂(κ u) ∂(oneDimMarkovMeasure (2 * m) δ t)
  set M := ⨆ δ ∈ Set.Icc (0 : ℝ) 1, gRisk δ
  have hle0 : (∫⁻ y, ENNReal.ofReal |δ₀ - y| ∂Q₀) ≤ M := by
    rw [← hR_eq δ₀]; exact le_biSup gRisk hδ₀_mem
  have hle1 : (∫⁻ y, ENNReal.ofReal |δ₁ - y| ∂Q₁) ≤ M := by
    rw [← hR_eq δ₁]; exact le_biSup gRisk hδ₁_mem
  have h2M : 2 * ENNReal.ofReal (1 / (32 * Real.sqrt n)) ≤ 2 * M := by
    calc 2 * ENNReal.ofReal (1 / (32 * Real.sqrt n))
        = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
          congr 1; dsimp [ε]; ring
      _ ≤ (∫⁻ y, ENNReal.ofReal |δ₀ - y| ∂Q₀) + ∫⁻ y, ENNReal.ofReal |δ₁ - y| ∂Q₁ := hsum_ge
      _ ≤ M + M := add_le_add hle0 hle1
      _ = 2 * M := (two_mul M).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp h2M

/-- Deterministic-estimator corollary of `prop5_impossibility_flip_estimation`. -/
theorem prop5_impossibility_flip_estimation_det {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2) :
    ENNReal.ofReal (1 / (32 * Real.sqrt (2 * (m : ℝ)))) ≤
      ⨅ (f : (Fin (2 * m) → ℝ) → ℝ) (_ : Measurable f),
        ⨆ δ ∈ Set.Icc (0 : ℝ) 1,
          ∫⁻ u, ENNReal.ofReal |δ - f u| ∂(oneDimMarkovMeasure (2 * m) δ t) := by
  refine le_iInf fun f ↦ le_iInf fun hf ↦ ?_
  let κ : Kernel (Fin (2 * m) → ℝ) ℝ := Kernel.deterministic f hf
  have hmk : IsMarkovKernel κ := inferInstance
  refine (prop5_impossibility_flip_estimation hm ht0 ht1).trans
    ((iInf₂_le κ hmk).trans ?_)
  refine iSup₂_mono fun δ _ ↦ lintegral_mono fun u ↦ ?_
  simp [κ, Kernel.deterministic_apply, lintegral_dirac]

end ImpossibilityLowerBound

end Papers.arxiv_2206_02455
