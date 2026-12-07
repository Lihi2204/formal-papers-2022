module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v2),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2207_00504.CavityMethod1RSB
public import Papers.arxiv_2207_00504.CavityMethodRS
public import Papers.arxiv_2207_00504.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Finite-Temperature 1RSB at `x = 1` and Overlap Ordering

Formalizes the `x = 1` simplifications and overlap ordering (`arXiv:2207.00504v2`, Appendix B.1,
, and Section V.2) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **`x = 1` reductions (`(148)-(222)`)**: `meanMsg`, `(153)-(154)`, mean-message RS fixed-point
   reduction `(157)` (`meanMsg_oneRSBVarMap_xOne`, `meanMsg_oneRSBFactorMap_xOne`,
   `isRSMeasureFixedPoint_map_meanMsg_of_isPop1RSBFixedPoint_xOne`), general potential identity
   `(206)` (`potential1RSB_xOne_eq_rsNegBetaFreeEnergy`), `reweightMsgMeasure`, `nuReweight`,
   `IsXOneKernelFixedPoint`, `phiInt1RSB`, `complexityXOne`, `internalEnergyXOne`,
   `internalDistortionXOne`, general internal energy/distortion identities `(222)`
   (`internalEnergyXOne_eq_rsInternalEnergy`, `internalDistortionXOne_eq_rsDistortion`), and
   `Σ(1) = 0` on Dirac RS.
2. **Overlaps & `(204)` refutation**: `overlapQ0`, `overlapQ1`, `overlapQ0 ≤ overlapQ1`
   universally, `q₀ = q₁` on Dirac RS, and a bimodal witness with `q₀ = 0 < 1 / 4 = q₁`.

## Source correspondence & errata
* `sections/cavity_method_equations.tex:148-223`, `sections/cavity_method_results.tex:65-70`.
* Errata: `179-185` (`τ_i` subscript, `σ_k`), `204` (`q₀ > q₁` refuted by `overlapQ0_le_overlapQ1`
  and `exists_strict_overlap_disproving_eq204`), `211` (`a = 1..k → a = 1..d`).
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset MeasureTheory ProbabilityTheory

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

private lemma zmod2_sum_univ (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma measure_pi_dirac {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (x : ι → α) : (Measure.pi fun i ↦ Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq (μ := fun i ↦ Measure.dirac (x i)) fun s hs ↦ ?_
  classical
  by_cases hx : x ∈ Set.pi Set.univ s
  · rw [Measure.dirac_apply_of_mem hx]
    simp [fun i ↦ Measure.dirac_apply_of_mem (hx i (Set.mem_univ i))]
  · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hx]
    rw [Set.mem_univ_pi, not_forall] at hx; obtain ⟨i₀, hi₀⟩ := hx
    refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]

private lemma ae_pi_isProbDist {ι : Type*} [Fintype ι] {μ : ι → Measure SpinMsg}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∀ᵐ m ∂(μ i), IsProbDist m) :
    ∀ᵐ mVec : ι → SpinMsg ∂(Measure.pi μ), ∀ i : ι, IsProbDist (mVec i) := by
  rw [ae_all_iff]
  exact fun i ↦ (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hμ i)

private lemma measurableSet_isProbDist : MeasurableSet {m : SpinMsg | IsProbDist m} := by
  have heq : {m : SpinMsg | IsProbDist m} =
      (⋂ x : ZMod 2, {m : SpinMsg | 0 ≤ m x}) ∩ {m : SpinMsg | ∑ x : ZMod 2, m x = 1} := by
    ext m; simp [isProbDist_iff]
  exact heq ▸ (MeasurableSet.iInter fun x ↦ measurableSet_le measurable_const
    (measurable_pi_apply x)).inter ((measurableSet_singleton (1 : ℝ)).preimage
      (Finset.measurable_fun_sum _ fun x _ ↦ measurable_pi_apply x))

/-! ### 1. Simplifications at `x = 1` `(148)-(222)` -/

section XOneSimplifications

/-- Mean spin message `\bar{m}[P](σ) = ∫ m(σ) dP(m)` (`(148)`). -/
noncomputable def meanMsg (P : Measure SpinMsg) : SpinMsg := fun σ ↦ ∫ m : SpinMsg, m σ ∂P
/-- Definitional unfolding of `meanMsg`. -/
theorem meanMsg_def : meanMsg = fun (P : Measure SpinMsg) (σ : ZMod 2) ↦ ∫ m, m σ ∂P := by rfl
/-- Pointwise evaluation of `meanMsg`. -/
@[simp, grind =] theorem meanMsg_apply (P : Measure SpinMsg) (σ : ZMod 2) :
    meanMsg P σ = ∫ m : SpinMsg, m σ ∂P := by rfl

/-- `meanMsg P` is a probability distribution whenever `P` is a probability measure supported on
`IsProbDist`. -/
theorem isProbDist_meanMsg {P : Measure SpinMsg} [IsProbabilityMeasure P]
    (hP : ∀ᵐ m ∂P, IsProbDist m) : IsProbDist (meanMsg P) := by
  refine isProbDist_iff.mpr ⟨fun σ ↦ integral_nonneg_of_ae (hP.mono fun m hm ↦ hm.nonneg σ), ?_⟩
  have hint : ∀ σ : ZMod 2, Integrable (fun m : SpinMsg ↦ m σ) P := fun σ ↦
    Integrable.of_bound (measurable_pi_apply σ).aestronglyMeasurable 1
      (hP.mono fun m hm ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg σ)]; exact hm.le_one σ)
  simp_rw [meanMsg_apply]; rw [← integral_finsetSum _ fun σ _ ↦ hint σ]
  have h1 : (fun m : SpinMsg ↦ ∑ σ : ZMod 2, m σ) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    hP.mono fun m hm ↦ hm.sum_eq_one
  rw [integral_congr_ae h1]; simp

/-- Mean message of a Dirac mass is the point itself. -/
theorem meanMsg_dirac (m₀ : SpinMsg) : meanMsg (Measure.dirac m₀) = m₀ := by
  ext σ; rw [meanMsg_apply,
    integral_dirac' (fun m : SpinMsg ↦ m σ) m₀ (measurable_pi_apply σ).stronglyMeasurable]

private lemma integrable_pi_eval_prod_vec {n : ℕ} {P : Fin n → Measure SpinMsg}
    [∀ i, IsProbabilityMeasure (P i)] (hP : ∀ i, ∀ᵐ m ∂(P i), IsProbDist m)
    (y : Fin n → ZMod 2) :
    Integrable (fun v : Fin n → SpinMsg ↦ ∏ i : Fin n, v i (y i)) (Measure.pi P) := by
  refine Integrable.of_bound (Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_pi_apply (y i)).comp (measurable_pi_apply i)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_pi_isProbDist hP] with v hv
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
    rw [abs_of_nonneg ((hv i).nonneg (y i))]; exact (hv i).le_one (y i)

/-- Identity `(153)`: `Z^{1rsb}_{i→a}(Q; s)|_{x=1} = z_{i→a}(\bar{\hat{m}}[Q]; s)`. -/
theorem z1RSBVar_xOne_eq_bpVarNorm (β s : ℝ) {d : ℕ} {Q : Fin d → Measure SpinMsg}
    [∀ a, IsProbabilityMeasure (Q a)] (hQ : ∀ a, ∀ᵐ mHat ∂(Q a), IsProbDist mHat) :
    z1RSBVar β s 1 Q = bpVarNorm β s fun a ↦ meanMsg (Q a) := by
  rw [z1RSBVar_apply]; simp_rw [bpVarNorm_apply, Real.rpow_one, bpVarUnnorm_apply]
  rw [integral_finsetSum _ fun σ _ ↦ (integrable_pi_eval_prod_vec hQ (fun _ ↦ σ)).const_mul _]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod fun a (mHat : SpinMsg) ↦ mHat σ]
  simp_rw [meanMsg_apply]

/-- Identity `(154)`: `\hat{Z}^{1rsb}_{a→i}(P)|_{x=1} = \hat{z}_{a→i}(\bar{m}[P]) = 1`. -/
theorem z1RSBFactor_xOne_eq_bpFactorNorm_one {k : ℕ} {P : Fin k → Measure SpinMsg}
    [∀ j, IsProbabilityMeasure (P j)] (hP : ∀ j, ∀ᵐ m ∂(P j), IsProbDist m) :
    z1RSBFactor 1 P = bpFactorNorm (fun j ↦ meanMsg (P j)) ∧
      bpFactorNorm (fun j ↦ meanMsg (P j)) = 1 := by
  have h1 := bpFactorNorm_eq_one_of_isProbDist fun j ↦ isProbDist_meanMsg (hP j)
  exact ⟨(z1RSBFactor_eq_one 1 hP).trans h1.symm, h1⟩

/-- Identity `Z^{1rsb}_a(P)|_{x=1} = Z_a(\bar{m}[P])`. -/
theorem z1RSBFactorPartition_xOne_eq_bpFactorPartition {k : ℕ} {P : Fin k → Measure SpinMsg}
    [∀ j, IsProbabilityMeasure (P j)] (hP : ∀ j, ∀ᵐ m ∂(P j), IsProbDist m) :
    z1RSBFactorPartition 1 P = bpFactorPartition fun j ↦ meanMsg (P j) := by
  rw [z1RSBFactorPartition_apply]
  simp_rw [bpFactorPartition_apply, Real.rpow_one, bpFactorUnnorm_apply]
  rw [integral_finsetSum _ fun y _ ↦ by
    by_cases hy : (0 : ZMod 2) + ∑ j, y j = 0
    · simp only [hy, ↓reduceIte]; exact integrable_pi_eval_prod_vec hP y
    · simp only [hy, ↓reduceIte]; exact integrable_zero _ _ _]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : (0 : ZMod 2) + ∑ j, y j = 0
  · simp only [hy, ↓reduceIte]
    rw [integral_fintype_prod_eq_prod fun j (m : SpinMsg) ↦ m (y j)]; simp_rw [meanMsg_apply]
  · rw [zero_add] at hy; simp [hy]

/-- Identity `Z^{1rsb}_{ia}(P, Q)|_{x=1} = Z_{ia}(\bar{m}[P], \bar{\hat{m}}[Q])`. -/
theorem z1RSBEdge_xOne_eq_bpEdgeNorm {P Q : Measure SpinMsg}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ m ∂P, IsProbDist m) (hQ : ∀ᵐ mHat ∂Q, IsProbDist mHat) :
    z1RSBEdge 1 P Q = bpEdgeNorm (meanMsg P) (meanMsg Q) := by
  rw [z1RSBEdge_apply, bpEdgeNorm_apply]; simp_rw [Real.rpow_one, bpEdgeNorm_apply]
  have hint : ∀ σ : ZMod 2, Integrable (fun pq : SpinMsg × SpinMsg ↦ pq.1 σ * pq.2 σ)
      (P.prod Q) := fun σ ↦ by
    refine Integrable.of_bound (((measurable_pi_apply σ).comp measurable_fst).mul
      ((measurable_pi_apply σ).comp measurable_snd)).aestronglyMeasurable 1 ?_
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hP,
      measurePreserving_snd.quasiMeasurePreserving.ae hQ] with pq h1 h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h1.nonneg σ), abs_of_nonneg (h2.nonneg σ)]
    calc pq.1 σ * pq.2 σ ≤ 1 * pq.2 σ := mul_le_mul_of_nonneg_right (h1.le_one σ) (h2.nonneg σ)
      _ ≤ 1 := by linarith [h2.le_one σ]
  rw [integral_finsetSum _ fun σ _ ↦ hint σ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_prod_mul (fun m : SpinMsg ↦ m σ) (fun mHat : SpinMsg ↦ mHat σ),
    meanMsg_apply, meanMsg_apply]

private lemma measurable_integral_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {κ : α → Measure β} (hκ : Measurable κ) {f : β → ℝ} (hf : Measurable f) :
    Measurable fun a ↦ ∫ x, f x ∂(κ a) := by
  have hS : MeasurableSet {a | Integrable f (κ a)} := by
    simp_rw [Integrable, hf.aestronglyMeasurable, true_and]
    exact measurableSet_lt ((Measure.measurable_lintegral hf.eNorm).comp hκ) measurable_const
  have hfn : Measurable fun a ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂(κ a)).toReal -
      (∫⁻ x, ENNReal.ofReal (-f x) ∂(κ a)).toReal :=
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp hκ).ennreal_toReal.sub
      ((Measure.measurable_lintegral
        (ENNReal.measurable_ofReal.comp hf.neg)).comp hκ).ennreal_toReal
  have heq : (fun a ↦ ∫ x, f x ∂(κ a)) = Set.indicator {a | Integrable f (κ a)}
      (fun a ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂(κ a)).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂(κ a)).toReal) := by
    ext a; by_cases ha : a ∈ {a | Integrable f (κ a)}
    · rw [Set.indicator_of_mem ha]; exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ha
    · rw [Set.indicator_of_notMem ha]; exact integral_undef ha
  exact heq ▸ hfn.indicator hS

/-- Measurability of `meanMsg : Measure SpinMsg → SpinMsg`. -/
theorem measurable_meanMsg : Measurable meanMsg := by
  refine measurable_pi_iff.mpr fun σ ↦ ?_
  simp_rw [meanMsg_apply]
  exact measurable_integral_of_measurable measurable_id (measurable_pi_apply σ)

/-- Identity `(157)` (variable operator): at `x = 1`, the mean message of `oneRSBVarMap` equals
the RS variable operator `bpVarOp` evaluated on the incoming mean messages. -/
theorem meanMsg_oneRSBVarMap_xOne (β s : ℝ) {d : ℕ} {Q : Fin d → Measure SpinMsg}
    [∀ a, IsProbabilityMeasure (Q a)] (hQ : ∀ a, ∀ᵐ mHat ∂(Q a), IsProbDist mHat) :
    meanMsg (oneRSBVarMap β s 1 Q) = bpVarOp β s fun a ↦ meanMsg (Q a) := by
  have hz_eq : z1RSBVar β s 1 Q = bpVarNorm β s fun a ↦ meanMsg (Q a) :=
    z1RSBVar_xOne_eq_bpVarNorm β s hQ
  have hmean_nn : ∀ a x, 0 ≤ meanMsg (Q a) x := fun a x ↦ (isProbDist_meanMsg (hQ a)).nonneg x
  ext σ
  rw [meanMsg_apply, oneRSBVarMap_apply, integral_map (measurable_bpVarOp β s d).aemeasurable
    (measurable_pi_apply σ).aestronglyMeasurable]
  simp_rw [Real.rpow_one, hz_eq]
  have hdens_meas : Measurable fun mHat : Fin d → SpinMsg ↦
      ENNReal.ofReal (bpVarNorm β s mHat / bpVarNorm β s fun a ↦ meanMsg (Q a)) :=
    ENNReal.measurable_ofReal.comp ((measurable_bpVarNorm β s d).div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rcases eq_or_lt_of_le (bpVarNorm_nonneg β s hmean_nn) with h0 | hpos
  · rw [← h0, bpVarOp_apply, ← h0, div_zero]; simp
  · have hae : (fun mHat : Fin d → SpinMsg ↦
        (ENNReal.ofReal (bpVarNorm β s mHat / bpVarNorm β s fun a ↦ meanMsg (Q a))).toReal •
          bpVarOp β s mHat σ) =ᵐ[Measure.pi Q]
        fun mHat ↦ (Real.exp (β * s * spinOfBit σ) / bpVarNorm β s fun a ↦ meanMsg (Q a)) *
          ∏ a : Fin d, mHat a σ := by
      filter_upwards [ae_pi_isProbDist hQ] with mHat hmHat
      have hm_nn : ∀ a x, 0 ≤ mHat a x := fun a x ↦ (hmHat a).nonneg x
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (bpVarNorm_nonneg β s hm_nn) hpos.le),
        bpVarOp_apply]
      by_cases hnm : bpVarNorm β s mHat = 0
      · have hu0 : bpVarUnnorm β s mHat σ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ bpVarUnnorm_nonneg β s hm_nn z).mp
            (by rw [← bpVarNorm_apply, hnm]) σ (Finset.mem_univ σ)
        have hprod0 : ∏ a : Fin d, mHat a σ = 0 := by
          rw [bpVarUnnorm_apply, mul_eq_zero] at hu0; exact hu0.resolve_left (Real.exp_pos _).ne'
        rw [hnm, zero_div, zero_mul, hprod0, mul_zero]
      · rw [bpVarUnnorm_apply]; field_simp [hnm]
    rw [integral_congr_ae hae, integral_const_mul,
      integral_fintype_prod_eq_prod fun a (mHat : SpinMsg) ↦ mHat σ]
    simp_rw [← meanMsg_apply]; rw [bpVarOp_apply, bpVarUnnorm_apply, div_mul_eq_mul_div]

/-- Identity `(157)` (factor operator): at `x = 1`, the mean message of `oneRSBFactorMap` equals
the RS factor operator `bpFactorOp` evaluated on the incoming mean messages. -/
theorem meanMsg_oneRSBFactorMap_xOne {k : ℕ} {P : Fin k → Measure SpinMsg}
    [∀ j, IsProbabilityMeasure (P j)] (hP : ∀ j, ∀ᵐ m ∂(P j), IsProbDist m) :
    meanMsg (oneRSBFactorMap 1 P) = bpFactorOp fun j ↦ meanMsg (P j) := by
  have hz : z1RSBFactor 1 P = 1 := z1RSBFactor_eq_one 1 hP
  have hdens : (Measure.pi P).withDensity (fun m ↦
      ENNReal.ofReal ((bpFactorNorm m) ^ (1 : ℝ) / z1RSBFactor 1 P)) = Measure.pi P := by
    have hae : (fun m : Fin k → SpinMsg ↦
        ENNReal.ofReal ((bpFactorNorm m) ^ (1 : ℝ) / z1RSBFactor 1 P)) =ᵐ[Measure.pi P] 1 := by
      filter_upwards [ae_pi_isProbDist hP] with m hm
      rw [hz, bpFactorNorm_eq_one_of_isProbDist hm, Real.one_rpow, div_one, ENNReal.ofReal_one]; rfl
    rw [withDensity_congr_ae hae, withDensity_one]
  ext σ
  rw [meanMsg_apply, oneRSBFactorMap_apply, hdens, integral_map
    (measurable_bpFactorOp k).aemeasurable (measurable_pi_apply σ).aestronglyMeasurable]
  have hae : (fun m : Fin k → SpinMsg ↦ bpFactorOp m σ) =ᵐ[Measure.pi P]
      fun m ↦ bpFactorUnnorm m σ := by
    filter_upwards [ae_pi_isProbDist hP] with m hm
    rw [bpFactorOp_eq_bpFactorUnnorm fun j ↦ (hm j).sum_eq_one]
  rw [integral_congr_ae hae]; simp_rw [bpFactorUnnorm_apply]
  rw [integral_finsetSum _ fun y _ ↦ by
    by_cases hy : σ + ∑ j, y j = 0
    · simp only [hy, ↓reduceIte]; exact integrable_pi_eval_prod_vec hP y
    · simp only [hy, ↓reduceIte]; exact integrable_zero _ _ _]
  rw [bpFactorOp_eq_bpFactorUnnorm fun j ↦ (isProbDist_meanMsg (hP j)).sum_eq_one,
    bpFactorUnnorm_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : σ + ∑ j, y j = 0
  · simp only [hy, ↓reduceIte]
    rw [integral_fintype_prod_eq_prod fun j (m : SpinMsg) ↦ m (y j)]; simp_rw [meanMsg_apply]
  · simp [hy]

private lemma measurable_dite_set {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S : Set α} (hS : MeasurableSet S) [DecidablePred (· ∈ S)] (f : ↥S → β) (hf : Measurable f)
    (b₀ : β) : Measurable fun a ↦ if ha : a ∈ S then f ⟨a, ha⟩ else b₀ := by
  classical
  intro U hU
  have hpre : (fun a ↦ if ha : a ∈ S then f ⟨a, ha⟩ else b₀) ⁻¹' U =
      ((↑) '' (f ⁻¹' U)) ∪ (if b₀ ∈ U then Sᶜ else ∅) := by
    ext a; by_cases ha : a ∈ S
    · simp only [Set.mem_preimage, ha, ↓reduceDIte, Set.mem_union, Set.mem_image]
      refine ⟨fun h ↦ Or.inl ⟨⟨a, ha⟩, h, rfl⟩, ?_⟩
      rintro (⟨x, hx, hxa⟩ | h); · exact hxa ▸ hx
      · split_ifs at h with hb; exacts [absurd ha h, by simp at h]
    · simp only [Set.mem_preimage, ha, ↓reduceDIte, Set.mem_union, Set.mem_image]
      split_ifs with hb
      · simp [ha, hb]
      · simp only [hb, Set.mem_empty_iff_false, or_false]
        exact ⟨False.elim, fun ⟨x, _, hxa⟩ ↦ ha (hxa ▸ x.2)⟩
  exact hpre ▸ MeasurableSet.union ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr
    (hf hU)) (by split_ifs; exacts [hS.compl, MeasurableSet.empty])

private noncomputable def piProbXOne (d : ℕ) (Ms : Fin d → Measure SpinMsg) :
    Measure (Fin d → SpinMsg) :=
  if _ : ∀ a, Ms a Set.univ = 1 then Measure.pi Ms else 0

private lemma measurable_piProbXOne (d : ℕ) : Measurable (piProbXOne d) := by
  have hS : MeasurableSet {Ms : Fin d → Measure SpinMsg | ∀ a, Ms a Set.univ = 1} := by
    have heq : {Ms : Fin d → Measure SpinMsg | ∀ a, Ms a Set.univ = 1} =
        ⋂ a : Fin d, {Ms : Fin d → Measure SpinMsg | Ms a Set.univ = 1} := by ext Ms; simp
    exact heq ▸ MeasurableSet.iInter fun a ↦ (measurableSet_singleton (1 : ENNReal)).preimage
      ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_pi_apply a))
  refine measurable_dite_set hS (fun q ↦ Measure.pi q.1) ?_ 0
  have : ∀ q : ↥{Ms : Fin d → Measure SpinMsg | ∀ a, Ms a Set.univ = 1},
      ∀ a : Fin d, IsProbabilityMeasure (q.1 a) := fun q a ↦ ⟨q.2 a⟩
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  have hfun : (fun q : ↥{Ms : Fin d → Measure SpinMsg | ∀ a, Ms a Set.univ = 1} ↦
      Measure.pi q.1 (Set.pi Set.univ s)) = fun q ↦ ∏ a : Fin d, q.1 a (s a) := by
    ext q; exact Measure.pi_pi q.1 s
  exact hfun ▸ Finset.measurable_fun_prod _ fun a _ ↦ (Measure.measurable_coe
    (hs a (Set.mem_univ a))).comp ((measurable_pi_apply a).comp measurable_subtype_coe)

private lemma ae_pi_prob_isProbDist {n : ℕ} {cM : Measure (Measure SpinMsg)}
    [IsProbabilityMeasure cM]
    (hcM : ∀ᵐ M ∂cM, IsProbabilityMeasure M ∧ ∀ᵐ m ∂M, IsProbDist m) :
    ∀ᵐ Ms : Fin n → Measure SpinMsg ∂(Measure.pi fun _ : Fin n ↦ cM),
      ∀ i : Fin n, IsProbabilityMeasure (Ms i) ∧ ∀ᵐ m ∂(Ms i), IsProbDist m := by
  rw [ae_all_iff]
  exact fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ cM) i).quasiMeasurePreserving.ae hcM

private lemma measurable_meanMsg_pi (n : ℕ) :
    Measurable (fun (Ms : Fin n → Measure SpinMsg) i ↦ meanMsg (Ms i)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_meanMsg.comp (measurable_pi_apply i)

private lemma aemeasurable_oneRSBMap_xOne_pi {n : ℕ} (norm : (Fin n → SpinMsg) → ℝ)
    (op : (Fin n → SpinMsg) → SpinMsg) (hnorm : Measurable norm) (hop : Measurable op)
    {cM : Measure (Measure SpinMsg)} [IsProbabilityMeasure cM]
    (hcM : ∀ᵐ M ∂cM, IsProbabilityMeasure M ∧ ∀ᵐ m ∂M, IsProbDist m)
    (hnn_prob : ∀ v : Fin n → SpinMsg, (∀ i, IsProbDist (v i)) → 0 ≤ norm v) :
    AEMeasurable (fun Ms : Fin n → Measure SpinMsg ↦
      Measure.map op ((Measure.pi Ms).withDensity fun v ↦
        ENNReal.ofReal ((norm v) ^ (1 : ℝ) / ∫ w, (norm w) ^ (1 : ℝ) ∂(Measure.pi Ms))))
      (Measure.pi fun _ : Fin n ↦ cM) := by
  let g_norm : (Fin n → SpinMsg) → ℝ := fun v ↦ max 0 (norm v)
  have hg_meas : Measurable g_norm := measurable_const.max hnorm
  let z_prob : (Fin n → Measure SpinMsg) → ℝ := fun Ms ↦ ∫ v, g_norm v ∂(piProbXOne n Ms)
  have hz_meas : Measurable z_prob :=
    measurable_integral_of_measurable (measurable_piProbXOne n) hg_meas
  have hz_nn : ∀ Ms, 0 ≤ z_prob Ms := fun Ms ↦ integral_nonneg fun v ↦ le_max_left 0 _
  let w_prob : (Fin n → Measure SpinMsg) → Measure (Fin n → SpinMsg) := fun Ms ↦
    (piProbXOne n Ms).withDensity fun v ↦ ENNReal.ofReal (g_norm v / z_prob Ms)
  have hw_meas : Measurable w_prob := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have heq : (fun Ms ↦ w_prob Ms A) = fun Ms ↦ ENNReal.ofReal (1 / z_prob Ms) *
        ∫⁻ v, A.indicator (fun u ↦ ENNReal.ofReal (g_norm u)) v ∂(piProbXOne n Ms) := by
      ext Ms; dsimp [w_prob]; rw [withDensity_apply _ hA, ← lintegral_indicator hA]
      have hconst : (fun v ↦ A.indicator (fun u ↦ ENNReal.ofReal (g_norm u / z_prob Ms)) v) =
          fun v ↦ ENNReal.ofReal (1 / z_prob Ms) *
            A.indicator (fun u ↦ ENNReal.ofReal (g_norm u)) v := by
        ext v; by_cases hv : v ∈ A
        · simp only [Set.indicator_of_mem hv]
          rw [div_eq_mul_one_div, mul_comm _ (1 / z_prob Ms),
            ENNReal.ofReal_mul (div_nonneg zero_le_one (hz_nn Ms))]
        · simp [hv]
      exact hconst ▸ lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp hg_meas).indicator hA)
    exact heq ▸ (ENNReal.measurable_ofReal.comp (measurable_const.div hz_meas)).mul
      ((Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp hg_meas).indicator hA)).comp
        (measurable_piProbXOne n))
  refine ⟨fun Ms ↦ Measure.map op (w_prob Ms), (Measure.measurable_map op hop).comp hw_meas, ?_⟩
  filter_upwards [ae_pi_prob_isProbDist (n := n) hcM] with Ms hMs
  have hprob : ∀ i : Fin n, IsProbabilityMeasure (Ms i) := fun i ↦ (hMs i).1
  have hMs_univ : ∀ i : Fin n, Ms i Set.univ = 1 := fun i ↦ (hMs i).1.measure_univ
  have hpi : piProbXOne n Ms = Measure.pi Ms := by simp [piProbXOne, hMs_univ]
  have hae_g : (fun v ↦ g_norm v) =ᵐ[Measure.pi Ms] fun v ↦ norm v := by
    filter_upwards [ae_pi_isProbDist fun i ↦ (hMs i).2] with v hv
    simp [g_norm, max_eq_right (hnn_prob v hv)]
  have hz_eq : z_prob Ms = ∫ w, norm w ∂(Measure.pi Ms) := by
    dsimp [z_prob]; rw [hpi]; exact integral_congr_ae hae_g
  have hw_eq : w_prob Ms = (Measure.pi Ms).withDensity fun v ↦
      ENNReal.ofReal ((norm v) ^ (1 : ℝ) / ∫ w, (norm w) ^ (1 : ℝ) ∂(Measure.pi Ms)) := by
    dsimp [w_prob]; simp_rw [Real.rpow_one]; rw [hpi, hz_eq]
    exact withDensity_congr_ae (hae_g.mono fun v hv ↦ by simp [hv])
  rw [hw_eq]

private lemma map_meanMsg_finsetSum {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (Measure SpinMsg)) :
    (∑ i ∈ s, μ i).map meanMsg = ∑ i ∈ s, (μ i).map meanMsg := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ measurable_meanMsg, ih]

private lemma isProbabilityMeasure_map_meanMsg (cM : Measure (Measure SpinMsg))
    [IsProbabilityMeasure cM] : IsProbabilityMeasure (cM.map meanMsg) :=
  ⟨by rw [Measure.map_apply measurable_meanMsg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- General `x = 1` mean-message fixed-point theorem (`(157)`): if `(cP, cQ)` solves the
population 1RSB equations at `x = 1` and is a.e.-supported on probability laws over `IsProbDist`,
then the pushforwards `(cP.map meanMsg, cQ.map meanMsg)` solve the finite-`T` RS fixed-point
equations `(30)-(32)`. -/
theorem isRSMeasureFixedPoint_map_meanMsg_of_isPop1RSBFixedPoint_xOne
    {lam p : ℕ → ℝ} {dMax kMax : ℕ} {β : ℝ} {cP cQ : Measure (Measure SpinMsg)}
    [IsProbabilityMeasure cP] [IsProbabilityMeasure cQ]
    (hcP : ∀ᵐ P ∂cP, IsProbabilityMeasure P ∧ ∀ᵐ m ∂P, IsProbDist m)
    (hcQ : ∀ᵐ Q ∂cQ, IsProbabilityMeasure Q ∧ ∀ᵐ m ∂Q, IsProbDist m)
    (hfp : IsPop1RSBFixedPoint lam p dMax kMax β 1 cP cQ) :
    IsRSMeasureFixedPoint lam p dMax kMax β (cP.map meanMsg) (cQ.map meanMsg) := by
  obtain ⟨hP_eq, hQ_eq⟩ := (isPop1RSBFixedPoint_iff _ _ _ _ _ _ _ _).mp hfp
  have := isProbabilityMeasure_map_meanMsg cP; have := isProbabilityMeasure_map_meanMsg cQ
  have hvar : cP.map meanMsg = rsVarUpdateMeasure lam dMax β (cQ.map meanMsg) := by
    conv_lhs => rw [hP_eq, oneRSBPopVarUpdate_apply]
    rw [map_meanMsg_finsetSum, rsVarUpdateMeasure_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Measure.map_smul _ measurable_meanMsg.aemeasurable,
      Measure.map_smul _ measurable_meanMsg.aemeasurable, map_meanMsg_finsetSum]
    congr 2; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hae_var : AEMeasurable
        (oneRSBVarMap β (spinOfBit y) 1 : (Fin d → Measure SpinMsg) → Measure SpinMsg)
        (Measure.pi fun _ : Fin d ↦ cQ) := by
      simp_rw [oneRSBVarMap_def, z1RSBVar_apply]
      exact aemeasurable_oneRSBMap_xOne_pi (bpVarNorm β (spinOfBit y))
        (bpVarOp β (spinOfBit y)) (measurable_bpVarNorm β (spinOfBit y) d)
        (measurable_bpVarOp β (spinOfBit y) d) hcQ fun v hv ↦
          bpVarNorm_nonneg β (spinOfBit y) fun a z ↦ (hv a).nonneg z
    rw [AEMeasurable.map_map_of_aemeasurable measurable_meanMsg.aemeasurable hae_var,
      bpStarPushforwardVar_apply]
    have hcongr : (meanMsg ∘ oneRSBVarMap β (spinOfBit y) 1) =ᵐ[Measure.pi fun _ : Fin d ↦ cQ]
        (bpVarOp β (spinOfBit y) ∘ fun (Qs : Fin d → Measure SpinMsg) a ↦ meanMsg (Qs a)) := by
      filter_upwards [ae_pi_prob_isProbDist (n := d) hcQ] with Qs hQs
      have : ∀ a, IsProbabilityMeasure (Qs a) := fun a ↦ (hQs a).1
      exact meanMsg_oneRSBVarMap_xOne β (spinOfBit y) fun a ↦ (hQs a).2
    rw [Measure.map_congr hcongr,
      ← Measure.map_map (measurable_bpVarOp β (spinOfBit y) d) (measurable_meanMsg_pi d),
      Measure.pi_map_pi fun _ ↦ measurable_meanMsg.aemeasurable]
  have hfac : cQ.map meanMsg = rsFactorUpdateMeasure p kMax (cP.map meanMsg) := by
    conv_lhs => rw [hQ_eq, oneRSBPopFactorUpdate_apply]
    rw [map_meanMsg_finsetSum, rsFactorUpdateMeasure_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.map_smul _ measurable_meanMsg.aemeasurable]; congr 1
    have hae_fac : AEMeasurable
        (oneRSBFactorMap 1 : (Fin k → Measure SpinMsg) → Measure SpinMsg)
        (Measure.pi fun _ : Fin k ↦ cP) := by
      simp_rw [oneRSBFactorMap_def, z1RSBFactor_apply]
      exact aemeasurable_oneRSBMap_xOne_pi bpFactorNorm bpFactorOp
        (measurable_bpFactorNorm k) (measurable_bpFactorOp k) hcP fun v hv ↦ by
          rw [bpFactorNorm_eq_one_of_isProbDist hv]; norm_num
    rw [AEMeasurable.map_map_of_aemeasurable measurable_meanMsg.aemeasurable hae_fac,
      bpStarPushforwardFactor_apply]
    have hcongr : (meanMsg ∘ oneRSBFactorMap 1) =ᵐ[Measure.pi fun _ : Fin k ↦ cP]
        (bpFactorOp ∘ fun (Ps : Fin k → Measure SpinMsg) j ↦ meanMsg (Ps j)) := by
      filter_upwards [ae_pi_prob_isProbDist (n := k) hcP] with Ps hPs
      have : ∀ j, IsProbabilityMeasure (Ps j) := fun j ↦ (hPs j).1
      exact meanMsg_oneRSBFactorMap_xOne fun j ↦ (hPs j).2
    rw [Measure.map_congr hcongr, ← Measure.map_map (measurable_bpFactorOp k)
      (measurable_meanMsg_pi k), Measure.pi_map_pi fun _ ↦ measurable_meanMsg.aemeasurable]
  exact (isRSMeasureFixedPoint_iff _ _ _ _ _ _ _).mpr ⟨hvar, hfac⟩

private lemma integral_pi_comp_meanMsg {n : ℕ} {cM : Measure (Measure SpinMsg)}
    [IsProbabilityMeasure cM] {f : (Fin n → SpinMsg) → ℝ} (hf : Measurable f) :
    (∫ Ms : Fin n → Measure SpinMsg, f (fun i ↦ meanMsg (Ms i)) ∂(Measure.pi fun _ : Fin n ↦ cM)) =
      ∫ v : Fin n → SpinMsg, f v ∂(Measure.pi fun _ : Fin n ↦ cM.map meanMsg) := by
  have := isProbabilityMeasure_map_meanMsg cM
  rw [← Measure.pi_map_pi fun _ ↦ measurable_meanMsg.aemeasurable]
  exact (integral_map (measurable_meanMsg_pi n).aemeasurable hf.aestronglyMeasurable).symm

/-- General `x = 1` potential equality (`(206)`): for arbitrary probability populations `(cP, cQ)`
a.e.-supported on probability measures over `IsProbDist`, `Φ^{1rsb}(x = 1)` equals the RS
free-entropy density `-β F^{rs}` evaluated on `(cP.map meanMsg, cQ.map meanMsg)`. -/
theorem potential1RSB_xOne_eq_rsNegBetaFreeEnergy (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    {cP cQ : Measure (Measure SpinMsg)} [IsProbabilityMeasure cP] [IsProbabilityMeasure cQ]
    (hcP : ∀ᵐ P ∂cP, IsProbabilityMeasure P ∧ ∀ᵐ m ∂P, IsProbDist m)
    (hcQ : ∀ᵐ Q ∂cQ, IsProbabilityMeasure Q ∧ ∀ᵐ m ∂Q, IsProbDist m) :
    potential1RSB lam p dMax kMax β 1 cP cQ =
      rsNegBetaFreeEnergy lam p dMax kMax β (cP.map meanMsg) (cQ.map meanMsg) := by
  have hfac : ∀ k : ℕ, (∫ Ps : Fin k → Measure SpinMsg,
      Real.log (z1RSBFactorPartition 1 Ps) ∂(Measure.pi fun _ : Fin k ↦ cP)) =
      rsFactorFreeEnergyTerm k (cP.map meanMsg) := fun k ↦ by
    have hcongr : (fun Ps : Fin k → Measure SpinMsg ↦ Real.log (z1RSBFactorPartition 1 Ps))
        =ᵐ[Measure.pi fun _ : Fin k ↦ cP]
        fun Ps ↦ Real.log (bpFactorPartition fun j ↦ meanMsg (Ps j)) := by
      filter_upwards [ae_pi_prob_isProbDist (n := k) hcP] with Ps hPs
      have : ∀ j, IsProbabilityMeasure (Ps j) := fun j ↦ (hPs j).1
      rw [z1RSBFactorPartition_xOne_eq_bpFactorPartition fun j ↦ (hPs j).2]
    rw [integral_congr_ae hcongr, rsFactorFreeEnergyTerm_apply]
    exact integral_pi_comp_meanMsg (Real.measurable_log.comp (measurable_bpFactorPartition k))
  have hvar : ∀ (y : ZMod 2) (d : ℕ), (∫ Qs : Fin d → Measure SpinMsg,
      Real.log (z1RSBVar β (spinOfBit y) 1 Qs) ∂(Measure.pi fun _ : Fin d ↦ cQ)) =
      rsVarFreeEnergyTerm β (spinOfBit y) d (cQ.map meanMsg) := fun y d ↦ by
    have hcongr : (fun Qs : Fin d → Measure SpinMsg ↦ Real.log (z1RSBVar β (spinOfBit y) 1 Qs))
        =ᵐ[Measure.pi fun _ : Fin d ↦ cQ]
        fun Qs ↦ Real.log (bpVarNorm β (spinOfBit y) fun a ↦ meanMsg (Qs a)) := by
      filter_upwards [ae_pi_prob_isProbDist (n := d) hcQ] with Qs hQs
      have : ∀ a, IsProbabilityMeasure (Qs a) := fun a ↦ (hQs a).1
      rw [z1RSBVar_xOne_eq_bpVarNorm β (spinOfBit y) fun a ↦ (hQs a).2]
    rw [integral_congr_ae hcongr, rsVarFreeEnergyTerm_apply]
    exact integral_pi_comp_meanMsg
      (Real.measurable_log.comp (measurable_bpVarNorm β (spinOfBit y) d))
  have hedge : (∫ PQ : Measure SpinMsg × Measure SpinMsg,
      Real.log (z1RSBEdge 1 PQ.1 PQ.2) ∂(cP.prod cQ)) =
      rsEdgeFreeEnergyTerm (cP.map meanMsg) (cQ.map meanMsg) := by
    have hcongr : (fun PQ : Measure SpinMsg × Measure SpinMsg ↦ Real.log (z1RSBEdge 1 PQ.1 PQ.2))
        =ᵐ[cP.prod cQ] fun PQ ↦ Real.log (bpEdgeNorm (meanMsg PQ.1) (meanMsg PQ.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcP,
        Measure.quasiMeasurePreserving_snd.ae hcQ] with PQ h1 h2
      have := h1.1; have := h2.1; rw [z1RSBEdge_xOne_eq_bpEdgeNorm h1.2 h2.2]
    have hpair : Measurable (Prod.map meanMsg meanMsg) :=
      (measurable_meanMsg.comp measurable_fst).prodMk (measurable_meanMsg.comp measurable_snd)
    have hf : Measurable fun pq : SpinMsg × SpinMsg ↦ Real.log (bpEdgeNorm pq.1 pq.2) :=
      Real.measurable_log.comp measurable_bpEdgeNorm
    rw [integral_congr_ae hcongr, rsEdgeFreeEnergyTerm_apply,
      Measure.map_prod_map cP cQ measurable_meanMsg measurable_meanMsg]
    exact (integral_map hpair.aemeasurable hf.aestronglyMeasurable).symm
  rw [potential1RSB_apply, rsNegBetaFreeEnergy_apply]
  simp_rw [hfac, hvar]; rw [hedge]; ring

/-- Reweighted spin-conditional message measure `P_σ(m) = (m(σ) / \bar{m}[P](σ)) P(m)`
(`(168)-(169)`). -/
noncomputable def reweightMsgMeasure (P : Measure SpinMsg) (σ : ZMod 2) : Measure SpinMsg :=
  P.withDensity fun m ↦ ENNReal.ofReal (m σ / meanMsg P σ)
/-- Definitional unfolding of `reweightMsgMeasure`. -/
theorem reweightMsgMeasure_def (P : Measure SpinMsg) (σ : ZMod 2) :
    reweightMsgMeasure P σ = P.withDensity fun m ↦ ENNReal.ofReal (m σ / meanMsg P σ) := by rfl
/-- Pointwise evaluation of `reweightMsgMeasure`. -/
@[simp, grind =] theorem reweightMsgMeasure_apply (P : Measure SpinMsg) (σ : ZMod 2) :
    reweightMsgMeasure P σ = P.withDensity fun m ↦ ENNReal.ofReal (m σ / meanMsg P σ) := by rfl

/-- `reweightMsgMeasure P σ` is a probability measure whenever `P` is a probability measure
supported on `IsProbDist` and `0 < meanMsg P σ`. -/
theorem isProbabilityMeasure_reweightMsgMeasure {P : Measure SpinMsg} [IsProbabilityMeasure P]
    (hP : ∀ᵐ m ∂P, IsProbDist m) {σ : ZMod 2} (hpos : 0 < meanMsg P σ) :
    IsProbabilityMeasure (reweightMsgMeasure P σ) := by
  have hint : Integrable (fun m : SpinMsg ↦ m σ / meanMsg P σ) P :=
    (Integrable.of_bound (measurable_pi_apply σ).aestronglyMeasurable 1 (hP.mono fun m hm ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg σ)]; exact hm.le_one σ)).div_const _
  refine ⟨?_⟩
  rw [reweightMsgMeasure_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (hP.mono fun m hm ↦ div_nonneg (hm.nonneg σ) hpos.le),
    integral_div, ← meanMsg_apply, div_self hpos.ne', ENNReal.ofReal_one]

/-- On a Dirac mass with `m₀ σ ≠ 0`, `reweightMsgMeasure (Measure.dirac m₀) σ = Measure.dirac m₀`.
-/
theorem reweightMsgMeasure_dirac_of_ne_zero (m₀ : SpinMsg) {σ : ZMod 2} (hne : m₀ σ ≠ 0) :
    reweightMsgMeasure (Measure.dirac m₀) σ = Measure.dirac m₀ := by
  rw [reweightMsgMeasure_apply, meanMsg_dirac]; ext A hA
  have hm : Measurable (A.indicator fun m : SpinMsg ↦ ENNReal.ofReal (m σ / m₀ σ)) :=
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply σ).div_const _)).indicator hA
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_dirac' _ hm]
  by_cases hmem : m₀ ∈ A
  · simp [hmem, div_self hne, Measure.dirac_apply_of_mem]
  · simp [hmem, Measure.dirac_apply' _ hA]

/-- On a Dirac mass with `m₀ σ = 0`, `reweightMsgMeasure (Measure.dirac m₀) σ = 0`. -/
theorem reweightMsgMeasure_dirac_of_zero (m₀ : SpinMsg) {σ : ZMod 2} (hz : m₀ σ = 0) :
    reweightMsgMeasure (Measure.dirac m₀) σ = 0 := by
  rw [reweightMsgMeasure_apply, meanMsg_dirac, hz]; ext A hA
  have hm : Measurable (A.indicator fun m : SpinMsg ↦ ENNReal.ofReal (m σ / 0)) :=
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply σ).div_const _)).indicator hA
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_dirac' _ hm]; simp

/-- Fundamental expectation identity `meanMsg P σ * ∫ f dP_σ = ∫ m(σ) f(m) dP`, valid even when
`meanMsg P σ = 0`. -/
theorem meanMsg_mul_integral_reweightMsgMeasure {P : Measure SpinMsg} [IsProbabilityMeasure P]
    (hP : ∀ᵐ m ∂P, IsProbDist m) {f : SpinMsg → ℝ} (σ : ZMod 2) :
    meanMsg P σ * ∫ m : SpinMsg, f m ∂(reweightMsgMeasure P σ) =
      ∫ m : SpinMsg, m σ * f m ∂P := by
  have hm_meas : Measurable fun m : SpinMsg ↦ ENNReal.ofReal (m σ / meanMsg P σ) :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply σ).div_const _)
  rw [reweightMsgMeasure_apply,
    integral_withDensity_eq_integral_toReal_smul hm_meas (Filter.Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top)]
  rcases eq_or_lt_of_le ((isProbDist_meanMsg hP).nonneg σ) with h0 | hpos
  · rw [← h0, zero_mul]
    have hint : Integrable (fun m : SpinMsg ↦ m σ) P :=
      Integrable.of_bound (measurable_pi_apply σ).aestronglyMeasurable 1 (hP.mono fun m hm ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg σ)]; exact hm.le_one σ)
    have hzero : (fun m : SpinMsg ↦ m σ) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hP.mono fun m hm ↦ hm.nonneg σ) hint).mp
        (by rw [← meanMsg_apply, ← h0])
    have hprod_zero : (fun m : SpinMsg ↦ m σ * f m) =ᵐ[P] 0 := by
      filter_upwards [hzero] with m hm; simp [hm]
    rw [integral_congr_ae hprod_zero]; simp
  · have hsmul : (fun m : SpinMsg ↦ (ENNReal.ofReal (m σ / meanMsg P σ)).toReal • f m) =ᵐ[P]
        fun m : SpinMsg ↦ (m σ / meanMsg P σ) * f m := by
      filter_upwards [hP] with m hm
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hm.nonneg σ) hpos.le)]
    rw [integral_congr_ae hsmul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
    field_simp [hpos.ne']

/-- Parity reweighting kernel `ν(τ_1,...,τ_k | \bar{m}_1,...,\bar{m}_k, σ)` (`(185)`, fixing the
`σ_d → σ_k` index typo on the LHS). -/
noncomputable def nuReweight {k : ℕ} (mBar : Fin k → SpinMsg) (σ : ZMod 2)
    (τ : Fin k → ZMod 2) : ℝ :=
  (if σ + ∑ i, τ i = 0 then ∏ i : Fin k, mBar i (τ i) else 0) / bpFactorUnnorm mBar σ
/-- Definitional unfolding of `nuReweight`. -/
theorem nuReweight_def {k : ℕ} (mBar : Fin k → SpinMsg) (σ : ZMod 2) : nuReweight mBar σ = fun τ ↦
    (if σ + ∑ i, τ i = 0 then ∏ i : Fin k, mBar i (τ i) else 0) / bpFactorUnnorm mBar σ := by rfl
/-- Pointwise evaluation of `nuReweight`. -/
@[simp, grind =] theorem nuReweight_apply {k : ℕ} (mBar : Fin k → SpinMsg) (σ : ZMod 2)
    (τ : Fin k → ZMod 2) : nuReweight mBar σ τ =
      (if σ + ∑ i, τ i = 0 then ∏ i : Fin k, mBar i (τ i) else 0) / bpFactorUnnorm mBar σ := by rfl

/-- Nonnegativity of `nuReweight` on nonnegative messages. -/
theorem nuReweight_nonneg {k : ℕ} {mBar : Fin k → SpinMsg} (hm : ∀ i x, 0 ≤ mBar i x)
    (σ : ZMod 2) (τ : Fin k → ZMod 2) : 0 ≤ nuReweight mBar σ τ := by
  rw [nuReweight_apply]; refine div_nonneg ?_ (bpFactorUnnorm_nonneg hm σ)
  split_ifs; exacts [Finset.prod_nonneg fun i _ ↦ hm i (τ i), le_rfl]

/-- Normalization `∑ τ, nuReweight mBar σ τ = 1` when `0 < bpFactorUnnorm mBar σ`. -/
theorem sum_nuReweight_eq_one {k : ℕ} {mBar : Fin k → SpinMsg} {σ : ZMod 2}
    (hz : 0 < bpFactorUnnorm mBar σ) : ∑ τ : Fin k → ZMod 2, nuReweight mBar σ τ = 1 := by
  simp_rw [nuReweight_apply, ← Finset.sum_div, ← bpFactorUnnorm_apply]; exact div_self hz.ne'

/-- Joint law `P_σ(m | \bar{m}) P^{rs}(\bar{m})` on `SpinMsg × SpinMsg` (`(177)-(180)`). -/
noncomputable def xOneJointLaw (Prs : Measure SpinMsg) (condP : SpinMsg → Measure SpinMsg)
    (σ : ZMod 2) : Measure (SpinMsg × SpinMsg) :=
  Prs.bind fun mBar ↦ Measure.map (fun m ↦ (mBar, m)) (reweightMsgMeasure (condP mBar) σ)
/-- Definitional unfolding of `xOneJointLaw`. -/
theorem xOneJointLaw_def (Prs : Measure SpinMsg) (condP : SpinMsg → Measure SpinMsg) (σ : ZMod 2) :
    xOneJointLaw Prs condP σ = Prs.bind fun mBar ↦
      Measure.map (fun m ↦ (mBar, m)) (reweightMsgMeasure (condP mBar) σ) := by rfl
/-- Pointwise evaluation of `xOneJointLaw`. -/
@[simp, grind =] theorem xOneJointLaw_apply (Prs : Measure SpinMsg)
    (condP : SpinMsg → Measure SpinMsg) (σ : ZMod 2) : xOneJointLaw Prs condP σ =
      Prs.bind fun mBar ↦ Measure.map (fun m ↦ (mBar, m)) (reweightMsgMeasure (condP mBar) σ) :=
  by rfl

/-- Right-hand side of the `x = 1` variable kernel equation `(177)-(178)`. -/
noncomputable def xOnePopVarStep (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) (Qrs : Measure SpinMsg)
    (condQ : SpinMsg → Measure SpinMsg) (σ : ZMod 2) : Measure (SpinMsg × SpinMsg) :=
  ∑ d ∈ Finset.range dMax, ENNReal.ofReal (excessDegreeResidual lam dMax d) •
    (ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2, (Measure.pi fun _ : Fin d ↦ Qrs).bind fun lhm ↦
      Measure.map (fun hm ↦ (bpVarOp β (spinOfBit y) lhm, bpVarOp β (spinOfBit y) hm))
        (Measure.pi fun a ↦ reweightMsgMeasure (condQ (lhm a)) σ))
/-- Definitional unfolding of `xOnePopVarStep`. -/
theorem xOnePopVarStep_def (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) (Qrs : Measure SpinMsg)
    (condQ : SpinMsg → Measure SpinMsg) (σ : ZMod 2) : xOnePopVarStep lam dMax β Qrs condQ σ =
      ∑ d ∈ Finset.range dMax, ENNReal.ofReal (excessDegreeResidual lam dMax d) •
        (ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2, (Measure.pi fun _ : Fin d ↦ Qrs).bind fun lhm ↦
          Measure.map (fun hm ↦ (bpVarOp β (spinOfBit y) lhm, bpVarOp β (spinOfBit y) hm))
            (Measure.pi fun a ↦ reweightMsgMeasure (condQ (lhm a)) σ)) := by rfl
/-- Pointwise evaluation of `xOnePopVarStep`. -/
@[simp, grind =] theorem xOnePopVarStep_apply (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    (Qrs : Measure SpinMsg) (condQ : SpinMsg → Measure SpinMsg) (σ : ZMod 2) :
    xOnePopVarStep lam dMax β Qrs condQ σ = ∑ d ∈ Finset.range dMax,
      ENNReal.ofReal (excessDegreeResidual lam dMax d) • (ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2,
        (Measure.pi fun _ : Fin d ↦ Qrs).bind fun lhm ↦
          Measure.map (fun hm ↦ (bpVarOp β (spinOfBit y) lhm, bpVarOp β (spinOfBit y) hm))
            (Measure.pi fun a ↦ reweightMsgMeasure (condQ (lhm a)) σ)) := by rfl

/-- Right-hand side of the `x = 1` factor kernel equation `(179)-(180)` (restoring the `τ_i`
subscript on `P_{τ_i}(m_i | \bar{m}_i)` and summing over all excess degrees `0 ≤ k < kMax`). -/
noncomputable def xOnePopFactorStep (p : ℕ → ℝ) (kMax : ℕ) (Prs : Measure SpinMsg)
    (condP : SpinMsg → Measure SpinMsg) (σ : ZMod 2) : Measure (SpinMsg × SpinMsg) :=
  ∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual p kMax k) •
    ((Measure.pi fun _ : Fin k ↦ Prs).bind fun lm ↦ ∑ τ : Fin k → ZMod 2,
      ENNReal.ofReal (nuReweight lm σ τ) • Measure.map (fun m ↦ (bpFactorOp lm, bpFactorOp m))
        (Measure.pi fun i ↦ reweightMsgMeasure (condP (lm i)) (τ i)))
/-- Definitional unfolding of `xOnePopFactorStep`. -/
theorem xOnePopFactorStep_def (p : ℕ → ℝ) (kMax : ℕ) (Prs : Measure SpinMsg)
    (condP : SpinMsg → Measure SpinMsg) (σ : ZMod 2) : xOnePopFactorStep p kMax Prs condP σ =
      ∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual p kMax k) •
        ((Measure.pi fun _ : Fin k ↦ Prs).bind fun lm ↦ ∑ τ : Fin k → ZMod 2,
          ENNReal.ofReal (nuReweight lm σ τ) •
            Measure.map (fun m ↦ (bpFactorOp lm, bpFactorOp m))
              (Measure.pi fun i ↦ reweightMsgMeasure (condP (lm i)) (τ i))) := by rfl
/-- Pointwise evaluation of `xOnePopFactorStep`. -/
@[simp, grind =] theorem xOnePopFactorStep_apply (p : ℕ → ℝ) (kMax : ℕ) (Prs : Measure SpinMsg)
    (condP : SpinMsg → Measure SpinMsg) (σ : ZMod 2) : xOnePopFactorStep p kMax Prs condP σ =
      ∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual p kMax k) •
        ((Measure.pi fun _ : Fin k ↦ Prs).bind fun lm ↦ ∑ τ : Fin k → ZMod 2,
          ENNReal.ofReal (nuReweight lm σ τ) •
            Measure.map (fun m ↦ (bpFactorOp lm, bpFactorOp m))
              (Measure.pi fun i ↦ reweightMsgMeasure (condP (lm i)) (τ i))) := by rfl

/-- Closed `x = 1` population kernel fixed-point equations `(177)-(181)`. -/
def IsXOneKernelFixedPoint (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (Prs Qrs : Measure SpinMsg) (condP condQ : SpinMsg → Measure SpinMsg) : Prop :=
  ∀ σ : ZMod 2, xOneJointLaw Prs condP σ = xOnePopVarStep lam dMax β Qrs condQ σ ∧
    xOneJointLaw Qrs condQ σ = xOnePopFactorStep p kMax Prs condP σ
/-- Definitional unfolding of `IsXOneKernelFixedPoint`. -/
theorem isXOneKernelFixedPoint_def (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (Prs Qrs : Measure SpinMsg) (condP condQ : SpinMsg → Measure SpinMsg) :
    IsXOneKernelFixedPoint lam p dMax kMax β Prs Qrs condP condQ = (∀ σ : ZMod 2,
      xOneJointLaw Prs condP σ = xOnePopVarStep lam dMax β Qrs condQ σ ∧
      xOneJointLaw Qrs condQ σ = xOnePopFactorStep p kMax Prs condP σ) := by rfl
/-- Characterization of `IsXOneKernelFixedPoint`. -/
@[simp, grind =] theorem isXOneKernelFixedPoint_iff (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (Prs Qrs : Measure SpinMsg) (condP condQ : SpinMsg → Measure SpinMsg) :
    IsXOneKernelFixedPoint lam p dMax kMax β Prs Qrs condP condQ ↔ ∀ σ : ZMod 2,
      xOneJointLaw Prs condP σ = xOnePopVarStep lam dMax β Qrs condQ σ ∧
      xOneJointLaw Qrs condQ σ = xOnePopFactorStep p kMax Prs condP σ := by rfl

private lemma finset_sum_bind {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → Measure β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).bind f = ∑ i ∈ s, (μ i).bind f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hjoin : ∀ ν₁ ν₂ : Measure (Measure β), (ν₁ + ν₂).join = ν₁.join + ν₂.join :=
      fun ν₁ ν₂ ↦ by ext A hA; simp [Measure.join_apply hA, lintegral_add_measure]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.bind, Measure.map_add _ _ hf,
      hjoin, ← Measure.bind, ← Measure.bind, ih]

private lemma pi_reweight_dirac {ι : Type*} [Fintype ι] (v : ι → SpinMsg) (τ : ι → ZMod 2) :
    (Measure.pi fun i : ι ↦ reweightMsgMeasure (Measure.dirac (v i)) (τ i)) =
      if ∀ i, v i (τ i) ≠ 0 then Measure.dirac v else 0 := by
  split_ifs with h
  · have hpi : (fun i : ι ↦ reweightMsgMeasure (Measure.dirac (v i)) (τ i)) =
        fun i ↦ Measure.dirac (v i) :=
      funext fun i ↦ reweightMsgMeasure_dirac_of_ne_zero (v i) (h i)
    rw [hpi, measure_pi_dirac]
  · push Not at h; obtain ⟨i₀, hi₀⟩ := h
    have : ∀ i, IsFiniteMeasure (reweightMsgMeasure (Measure.dirac (v i)) (τ i)) := fun i ↦ by
      by_cases hi : v i (τ i) = 0
      · rw [reweightMsgMeasure_dirac_of_zero (v i) hi]; infer_instance
      · rw [reweightMsgMeasure_dirac_of_ne_zero (v i) hi]; infer_instance
    refine Measure.measure_univ_eq_zero.mp ?_
    rw [Measure.pi_univ]; refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [reweightMsgMeasure_dirac_of_zero (v i₀) hi₀]; simp

/-- Trivial RS Dirac solution `(192)-(193)` of the closed `x = 1` equations `(177)-(181)`. -/
theorem isXOneKernelFixedPoint_dirac_of_isRSMeasureFixedPoint {lam p : ℕ → ℝ} {dMax kMax : ℕ}
    {β : ℝ} {Prs Qrs : Measure SpinMsg} [IsProbabilityMeasure Prs] [IsProbabilityMeasure Qrs]
    (hP : ∀ᵐ m ∂Prs, IsProbDist m) (hQ : ∀ᵐ m ∂Qrs, IsProbDist m)
    (hrs : IsRSMeasureFixedPoint lam p dMax kMax β Prs Qrs) :
    IsXOneKernelFixedPoint lam p dMax kMax β Prs Qrs Measure.dirac Measure.dirac := by
  intro σ; obtain ⟨hRS_P, hRS_Q⟩ := (isRSMeasureFixedPoint_iff _ _ _ _ _ _ _).mp hrs
  let K : SpinMsg → Measure (SpinMsg × SpinMsg) :=
    fun mBar ↦ if mBar σ = 0 then 0 else Measure.dirac (mBar, mBar)
  have hK_meas : Measurable K := Measurable.ite
    ((measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply σ))
    measurable_const (Measure.measurable_dirac.comp (measurable_id.prodMk measurable_id))
  have hK_eq : ∀ μ : Measure SpinMsg, xOneJointLaw μ Measure.dirac σ = μ.bind K := fun μ ↦ by
    rw [xOneJointLaw_apply]
    refine Measure.bind_congr_right (Filter.Eventually.of_forall fun mBar ↦ ?_); dsimp [K]
    by_cases hz : mBar σ = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h), reweightMsgMeasure_dirac_of_zero mBar hz,
        Measure.map_zero]
    · have hmeas : Measurable fun m : SpinMsg ↦ (mBar, m) := measurable_const.prodMk measurable_id
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), reweightMsgMeasure_dirac_of_ne_zero mBar hz,
        Measure.map_dirac' hmeas]
  refine ⟨?_, ?_⟩
  · rw [hK_eq Prs]; conv_lhs => rw [hRS_P, rsVarUpdateMeasure_apply]
    rw [finset_sum_bind _ _ hK_meas, xOnePopVarStep_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Measure.bind_smul _ _ hK_meas.aemeasurable, Measure.bind_smul _ _ hK_meas.aemeasurable,
      finset_sum_bind _ _ hK_meas]; congr 2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [bpStarPushforwardVar_apply,
      Measure.bind_map (measurable_bpVarOp β (spinOfBit y) d).aemeasurable hK_meas.aemeasurable]
    refine Measure.bind_congr_right ?_
    filter_upwards [ae_pi_isProbDist fun _ : Fin d ↦ hQ] with lhm hlhm
    rw [pi_reweight_dirac]
    have hzero_iff : (bpVarOp β (spinOfBit y) lhm σ = 0) ↔ ¬(∀ a, lhm a σ ≠ 0) := by
      have hnn := bpVarNorm_nonneg β (spinOfBit y) fun a z ↦ (hlhm a).nonneg z
      rw [bpVarOp_apply, div_eq_zero_iff, bpVarUnnorm_apply, mul_eq_zero,
        Finset.prod_eq_zero_iff]
      refine ⟨?_, fun h ↦ by
        push Not at h; obtain ⟨a, ha⟩ := h; exact Or.inl (Or.inr ⟨a, mem_univ a, ha⟩)⟩
      rintro ((hexp | ⟨a, _, ha⟩) | hnorm)
      · exact absurd hexp (Real.exp_pos _).ne'
      · exact fun h ↦ h a ha
      · intro h
        have hpos : 0 < bpVarNorm β (spinOfBit y) lhm := by
          rw [bpVarNorm_apply]; refine lt_of_lt_of_le ?_ (Finset.single_le_sum
            (fun z _ ↦ bpVarUnnorm_nonneg β (spinOfBit y) (fun a x ↦ (hlhm a).nonneg x) z)
            (Finset.mem_univ σ))
          rw [bpVarUnnorm_apply]; exact mul_pos (Real.exp_pos _)
            (Finset.prod_pos fun a _ ↦ lt_of_le_of_ne ((hlhm a).nonneg σ) (h a).symm)
        exact absurd hnorm hpos.ne'
    dsimp [K]; split_ifs with hz_op hz_all
    · exact absurd hz_all (hzero_iff.mp hz_op)
    · simp
    · rw [Measure.map_dirac' (measurable_const.prodMk (measurable_bpVarOp β (spinOfBit y) d))]
    · exact absurd (hzero_iff.mpr ‹_›) hz_op
  · rw [hK_eq Qrs]; conv_lhs => rw [hRS_Q, rsFactorUpdateMeasure_apply]
    rw [finset_sum_bind _ _ hK_meas, xOnePopFactorStep_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.bind_smul _ _ hK_meas.aemeasurable, bpStarPushforwardFactor_apply,
      Measure.bind_map (measurable_bpFactorOp k).aemeasurable hK_meas.aemeasurable]; congr 1
    refine Measure.bind_congr_right ?_
    filter_upwards [ae_pi_isProbDist fun _ : Fin k ↦ hP] with lm hlm
    have hterm : ∀ τ : Fin k → ZMod 2, ENNReal.ofReal (nuReweight lm σ τ) •
        Measure.map (fun m ↦ (bpFactorOp lm, bpFactorOp m))
          (Measure.pi fun i ↦ reweightMsgMeasure (Measure.dirac (lm i)) (τ i)) =
        ENNReal.ofReal (nuReweight lm σ τ) • Measure.dirac (bpFactorOp lm, bpFactorOp lm) :=
      fun τ ↦ by
        rw [pi_reweight_dirac]; split_ifs with hτ
        · rw [Measure.map_dirac' (measurable_const.prodMk (measurable_bpFactorOp k))]
        · push Not at hτ; obtain ⟨i₀, hi₀⟩ := hτ
          have hnu0 : nuReweight lm σ τ = 0 := by
            rw [nuReweight_apply, Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀]
            split_ifs <;> simp
          rw [hnu0, ENNReal.ofReal_zero, zero_smul, zero_smul]
    simp_rw [hterm, ← Finset.sum_smul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun τ _ ↦ nuReweight_nonneg (fun i x ↦ (hlm i).nonneg x) σ τ]
    have hop : bpFactorOp lm σ = bpFactorUnnorm lm σ := by
      rw [bpFactorOp_apply, bpFactorNorm_eq_one_of_isProbDist hlm, div_one]
    dsimp [K]; rw [hop]
    rcases eq_or_lt_of_le (bpFactorUnnorm_nonneg (fun i x ↦ (hlm i).nonneg x) σ) with h0 | hpos
    · have hnu_zero : ∑ τ : Fin k → ZMod 2, nuReweight lm σ τ = 0 :=
        Finset.sum_eq_zero fun τ _ ↦ by rw [nuReweight_apply, ← h0, div_zero]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0.symm h), hnu_zero, ENNReal.ofReal_zero, zero_smul]
    · rw [sum_nuReweight_eq_one hpos, ENNReal.ofReal_one, one_smul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne')]

/-- Variable term of the `x = 1` internal free energy `(211)` (correcting `k → d`). -/
noncomputable def phiIntVarTerm (β s : ℝ) (d : ℕ) (Qrs : Measure SpinMsg)
    (condQ : SpinMsg → Measure SpinMsg) : ℝ :=
  ∫ lhm : Fin d → SpinMsg, ∑ σ : ZMod 2, (bpVarUnnorm β s lhm σ / bpVarNorm β s lhm) *
    ∫ hm : Fin d → SpinMsg, Real.log (bpVarNorm β s hm)
      ∂(Measure.pi fun a ↦ reweightMsgMeasure (condQ (lhm a)) σ) ∂(Measure.pi fun _ : Fin d ↦ Qrs)
/-- Definitional unfolding of `phiIntVarTerm`. -/
theorem phiIntVarTerm_def (β s : ℝ) (d : ℕ) (Qrs : Measure SpinMsg)
    (condQ : SpinMsg → Measure SpinMsg) : phiIntVarTerm β s d Qrs condQ =
      ∫ lhm : Fin d → SpinMsg, ∑ σ : ZMod 2, (bpVarUnnorm β s lhm σ / bpVarNorm β s lhm) *
        ∫ hm : Fin d → SpinMsg, Real.log (bpVarNorm β s hm)
          ∂(Measure.pi fun a ↦ reweightMsgMeasure (condQ (lhm a)) σ)
        ∂(Measure.pi fun _ : Fin d ↦ Qrs) := by rfl
/-- Pointwise evaluation of `phiIntVarTerm`. -/
@[simp, grind =] theorem phiIntVarTerm_apply (β s : ℝ) (d : ℕ) (Qrs : Measure SpinMsg)
    (condQ : SpinMsg → Measure SpinMsg) : phiIntVarTerm β s d Qrs condQ =
      ∫ lhm : Fin d → SpinMsg, ∑ σ : ZMod 2, (bpVarUnnorm β s lhm σ / bpVarNorm β s lhm) *
        ∫ hm : Fin d → SpinMsg, Real.log (bpVarNorm β s hm)
          ∂(Measure.pi fun a ↦ reweightMsgMeasure (condQ (lhm a)) σ)
        ∂(Measure.pi fun _ : Fin d ↦ Qrs) := by rfl

/-- Factor term of the `x = 1` internal free energy `(212)`. -/
noncomputable def phiIntFactorTerm (k : ℕ) (Prs : Measure SpinMsg)
    (condP : SpinMsg → Measure SpinMsg) : ℝ :=
  ∫ lm : Fin k → SpinMsg, ∑ τ : Fin k → ZMod 2,
    ((if ∑ j, τ j = 0 then ∏ j : Fin k, lm j (τ j) else 0) / bpFactorPartition lm) *
      ∫ m : Fin k → SpinMsg, Real.log (bpFactorPartition m)
        ∂(Measure.pi fun j ↦ reweightMsgMeasure (condP (lm j)) (τ j))
    ∂(Measure.pi fun _ : Fin k ↦ Prs)
/-- Definitional unfolding of `phiIntFactorTerm`. -/
theorem phiIntFactorTerm_def (k : ℕ) (Prs : Measure SpinMsg) (condP : SpinMsg → Measure SpinMsg) :
    phiIntFactorTerm k Prs condP = ∫ lm : Fin k → SpinMsg, ∑ τ : Fin k → ZMod 2,
      ((if ∑ j, τ j = 0 then ∏ j : Fin k, lm j (τ j) else 0) / bpFactorPartition lm) *
        ∫ m : Fin k → SpinMsg, Real.log (bpFactorPartition m)
          ∂(Measure.pi fun j ↦ reweightMsgMeasure (condP (lm j)) (τ j))
      ∂(Measure.pi fun _ : Fin k ↦ Prs) := by rfl
/-- Pointwise evaluation of `phiIntFactorTerm`. -/
@[simp, grind =] theorem phiIntFactorTerm_apply (k : ℕ) (Prs : Measure SpinMsg)
    (condP : SpinMsg → Measure SpinMsg) : phiIntFactorTerm k Prs condP =
      ∫ lm : Fin k → SpinMsg, ∑ τ : Fin k → ZMod 2,
        ((if ∑ j, τ j = 0 then ∏ j : Fin k, lm j (τ j) else 0) / bpFactorPartition lm) *
          ∫ m : Fin k → SpinMsg, Real.log (bpFactorPartition m)
            ∂(Measure.pi fun j ↦ reweightMsgMeasure (condP (lm j)) (τ j))
        ∂(Measure.pi fun _ : Fin k ↦ Prs) := by rfl

/-- Edge term of the `x = 1` internal free energy `(213)`. -/
noncomputable def phiIntEdgeTerm (Prs Qrs : Measure SpinMsg)
    (condP condQ : SpinMsg → Measure SpinMsg) : ℝ :=
  ∫ pq : SpinMsg × SpinMsg, ∑ σ : ZMod 2, (pq.1 σ * pq.2 σ / bpEdgeNorm pq.1 pq.2) *
    ∫ mh : SpinMsg × SpinMsg, Real.log (bpEdgeNorm mh.1 mh.2)
      ∂((reweightMsgMeasure (condP pq.1) σ).prod (reweightMsgMeasure (condQ pq.2) σ))
    ∂(Prs.prod Qrs)
/-- Definitional unfolding of `phiIntEdgeTerm`. -/
theorem phiIntEdgeTerm_def (Prs Qrs : Measure SpinMsg) (condP condQ : SpinMsg → Measure SpinMsg) :
    phiIntEdgeTerm Prs Qrs condP condQ = ∫ pq : SpinMsg × SpinMsg, ∑ σ : ZMod 2,
      (pq.1 σ * pq.2 σ / bpEdgeNorm pq.1 pq.2) *
        ∫ mh : SpinMsg × SpinMsg, Real.log (bpEdgeNorm mh.1 mh.2)
          ∂((reweightMsgMeasure (condP pq.1) σ).prod (reweightMsgMeasure (condQ pq.2) σ))
      ∂(Prs.prod Qrs) := by rfl
/-- Pointwise evaluation of `phiIntEdgeTerm`. -/
@[simp, grind =] theorem phiIntEdgeTerm_apply (Prs Qrs : Measure SpinMsg)
    (condP condQ : SpinMsg → Measure SpinMsg) : phiIntEdgeTerm Prs Qrs condP condQ =
      ∫ pq : SpinMsg × SpinMsg, ∑ σ : ZMod 2, (pq.1 σ * pq.2 σ / bpEdgeNorm pq.1 pq.2) *
        ∫ mh : SpinMsg × SpinMsg, Real.log (bpEdgeNorm mh.1 mh.2)
          ∂((reweightMsgMeasure (condP pq.1) σ).prod (reweightMsgMeasure (condQ pq.2) σ))
        ∂(Prs.prod Qrs) := by rfl

/-- 1RSB internal free-entropy `φ_{int}(x = 1)` (`(211)-(215)`). -/
noncomputable def phiInt1RSB (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (Prs Qrs : Measure SpinMsg) (condP condQ : SpinMsg → Measure SpinMsg) : ℝ :=
  (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
      phiIntVarTerm β (spinOfBit y) d Qrs condQ +
    (profileAvgDeg lam dMax / profileAvgDeg p kMax) * ∑ k ∈ Finset.Icc 1 kMax,
      p k * phiIntFactorTerm k Prs condP -
    profileAvgDeg lam dMax * phiIntEdgeTerm Prs Qrs condP condQ
/-- Definitional unfolding of `phiInt1RSB`. -/
theorem phiInt1RSB_def (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ) (Prs Qrs : Measure SpinMsg)
    (condP condQ : SpinMsg → Measure SpinMsg) : phiInt1RSB lam p dMax kMax β Prs Qrs condP condQ =
      (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          phiIntVarTerm β (spinOfBit y) d Qrs condQ +
        (profileAvgDeg lam dMax / profileAvgDeg p kMax) * ∑ k ∈ Finset.Icc 1 kMax,
          p k * phiIntFactorTerm k Prs condP -
        profileAvgDeg lam dMax * phiIntEdgeTerm Prs Qrs condP condQ := by rfl
/-- Pointwise evaluation of `phiInt1RSB`. -/
@[simp, grind =] theorem phiInt1RSB_apply (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (Prs Qrs : Measure SpinMsg) (condP condQ : SpinMsg → Measure SpinMsg) :
    phiInt1RSB lam p dMax kMax β Prs Qrs condP condQ =
      (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          phiIntVarTerm β (spinOfBit y) d Qrs condQ +
        (profileAvgDeg lam dMax / profileAvgDeg p kMax) * ∑ k ∈ Finset.Icc 1 kMax,
          p k * phiIntFactorTerm k Prs condP -
        profileAvgDeg lam dMax * phiIntEdgeTerm Prs Qrs condP condQ := by rfl

/-- 1RSB complexity at `x = 1`: `Σ(x = 1) = Φ^{1rsb}(x = 1) - φ_{int}(x = 1)` (`(220)`). -/
noncomputable def complexityXOne (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (cP cQ : Measure (Measure SpinMsg)) (Prs Qrs : Measure SpinMsg)
    (condP condQ : SpinMsg → Measure SpinMsg) : ℝ :=
  potential1RSB lam p dMax kMax β 1 cP cQ - phiInt1RSB lam p dMax kMax β Prs Qrs condP condQ
/-- Definitional unfolding of `complexityXOne`. -/
theorem complexityXOne_def (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (cP cQ : Measure (Measure SpinMsg)) (Prs Qrs : Measure SpinMsg)
    (condP condQ : SpinMsg → Measure SpinMsg) :
    complexityXOne lam p dMax kMax β cP cQ Prs Qrs condP condQ =
      potential1RSB lam p dMax kMax β 1 cP cQ -
        phiInt1RSB lam p dMax kMax β Prs Qrs condP condQ := by rfl
/-- Pointwise evaluation of `complexityXOne`. -/
@[simp, grind =] theorem complexityXOne_apply (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (cP cQ : Measure (Measure SpinMsg)) (Prs Qrs : Measure SpinMsg)
    (condP condQ : SpinMsg → Measure SpinMsg) :
    complexityXOne lam p dMax kMax β cP cQ Prs Qrs condP condQ =
      potential1RSB lam p dMax kMax β 1 cP cQ -
        phiInt1RSB lam p dMax kMax β Prs Qrs condP condQ := by rfl

/-- 1RSB internal energy at `x = 1` (`(222)`). -/
noncomputable def internalEnergyXOne (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    (Qrs : Measure SpinMsg) (condQ : SpinMsg → Measure SpinMsg) : ℝ :=
  -(1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
    ∫ lhm : Fin d → SpinMsg, ∑ σ : ZMod 2,
      (bpVarUnnorm β (spinOfBit y) lhm σ / bpVarNorm β (spinOfBit y) lhm) *
        ∫ hm : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) hm
          ∂(Measure.pi fun a ↦ reweightMsgMeasure (condQ (lhm a)) σ)
      ∂(Measure.pi fun _ : Fin d ↦ Qrs)
/-- Definitional unfolding of `internalEnergyXOne`. -/
theorem internalEnergyXOne_def (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) (Qrs : Measure SpinMsg)
    (condQ : SpinMsg → Measure SpinMsg) : internalEnergyXOne lam dMax β Qrs condQ =
      -(1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
        ∫ lhm : Fin d → SpinMsg, ∑ σ : ZMod 2,
          (bpVarUnnorm β (spinOfBit y) lhm σ / bpVarNorm β (spinOfBit y) lhm) *
            ∫ hm : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) hm
              ∂(Measure.pi fun a ↦ reweightMsgMeasure (condQ (lhm a)) σ)
          ∂(Measure.pi fun _ : Fin d ↦ Qrs) := by rfl
/-- Pointwise evaluation of `internalEnergyXOne`. -/
@[simp, grind =] theorem internalEnergyXOne_apply (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    (Qrs : Measure SpinMsg) (condQ : SpinMsg → Measure SpinMsg) :
    internalEnergyXOne lam dMax β Qrs condQ = -(1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax,
      lam d * ∫ lhm : Fin d → SpinMsg, ∑ σ : ZMod 2,
        (bpVarUnnorm β (spinOfBit y) lhm σ / bpVarNorm β (spinOfBit y) lhm) *
          ∫ hm : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) hm
            ∂(Measure.pi fun a ↦ reweightMsgMeasure (condQ (lhm a)) σ)
        ∂(Measure.pi fun _ : Fin d ↦ Qrs) := by rfl

/-- 1RSB internal distortion at `x = 1`: `D_{int}(x = 1) = (1 + E_{int}(x = 1)) / 2` (`(222)`).
-/
noncomputable def internalDistortionXOne (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    (Qrs : Measure SpinMsg) (condQ : SpinMsg → Measure SpinMsg) : ℝ :=
  (1 + internalEnergyXOne lam dMax β Qrs condQ) / 2
/-- Definitional unfolding of `internalDistortionXOne`. -/
theorem internalDistortionXOne_def (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) (Qrs : Measure SpinMsg)
    (condQ : SpinMsg → Measure SpinMsg) : internalDistortionXOne lam dMax β Qrs condQ =
      (1 + internalEnergyXOne lam dMax β Qrs condQ) / 2 := by rfl
/-- Pointwise evaluation of `internalDistortionXOne`. -/
@[simp, grind =] theorem internalDistortionXOne_apply (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    (Qrs : Measure SpinMsg) (condQ : SpinMsg → Measure SpinMsg) :
    internalDistortionXOne lam dMax β Qrs condQ =
      (1 + internalEnergyXOne lam dMax β Qrs condQ) / 2 := by rfl

private lemma dirac_reweight_sum {ι : Type*} [Fintype ι] {v : ι → SpinMsg} {τ : ι → ZMod 2}
    {w : ℝ} (hzero : ¬(∀ i, v i (τ i) ≠ 0) → w = 0) (f : (ι → SpinMsg) → ℝ) :
    w * ∫ m : ι → SpinMsg, f m
        ∂(Measure.pi fun i ↦ reweightMsgMeasure (Measure.dirac (v i)) (τ i)) = w * f v := by
  rw [pi_reweight_dirac]; split_ifs with h
  · simp
  · rw [hzero h]; simp

private lemma dirac_bpVar_reweight_sum (β s : ℝ) {d : ℕ} (lhm : Fin d → SpinMsg)
    (f : (Fin d → SpinMsg) → ℝ) (hf : bpVarNorm β s lhm = 0 → f lhm = 0) :
    (∑ σ : ZMod 2, (bpVarUnnorm β s lhm σ / bpVarNorm β s lhm) *
      ∫ hm : Fin d → SpinMsg, f hm
        ∂(Measure.pi fun a ↦ reweightMsgMeasure (Measure.dirac (lhm a)) σ)) = f lhm := by
  have hterm : ∀ σ : ZMod 2, (bpVarUnnorm β s lhm σ / bpVarNorm β s lhm) *
      ∫ hm : Fin d → SpinMsg, f hm
        ∂(Measure.pi fun a ↦ reweightMsgMeasure (Measure.dirac (lhm a)) σ) =
      (bpVarUnnorm β s lhm σ / bpVarNorm β s lhm) * f lhm := fun σ ↦
    dirac_reweight_sum (fun h ↦ by
      push Not at h; obtain ⟨a, ha⟩ := h
      rw [bpVarUnnorm_apply, Finset.prod_eq_zero (Finset.mem_univ a) ha, mul_zero, zero_div]) f
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, ← bpVarNorm_apply]
  by_cases hz : bpVarNorm β s lhm = 0
  · rw [hz, zero_div, zero_mul, hf hz]
  · rw [div_self hz, one_mul]

/-- On the Dirac RS solution, `phiInt1RSB` coincides with `rsNegBetaFreeEnergy`. -/
theorem phiInt1RSB_dirac_eq_rsNegBetaFreeEnergy (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    {Prs Qrs : Measure SpinMsg} :
    phiInt1RSB lam p dMax kMax β Prs Qrs Measure.dirac Measure.dirac =
      rsNegBetaFreeEnergy lam p dMax kMax β Prs Qrs := by
  have hvar : ∀ (s : ℝ) (d : ℕ), phiIntVarTerm β s d Qrs Measure.dirac =
      rsVarFreeEnergyTerm β s d Qrs := fun s d ↦ by
    rw [phiIntVarTerm_apply, rsVarFreeEnergyTerm_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun lhm ↦ ?_)
    exact dirac_bpVar_reweight_sum β s lhm (fun hm ↦ Real.log (bpVarNorm β s hm))
      (fun hz ↦ by rw [hz, Real.log_zero])
  have hfac : ∀ k : ℕ, phiIntFactorTerm k Prs Measure.dirac =
      rsFactorFreeEnergyTerm k Prs := fun k ↦ by
    rw [phiIntFactorTerm_apply, rsFactorFreeEnergyTerm_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun lm ↦ ?_)
    have hterm : ∀ τ : Fin k → ZMod 2,
        ((if ∑ j, τ j = 0 then ∏ j : Fin k, lm j (τ j) else 0) / bpFactorPartition lm) *
          ∫ m : Fin k → SpinMsg, Real.log (bpFactorPartition m)
            ∂(Measure.pi fun j ↦ reweightMsgMeasure (Measure.dirac (lm j)) (τ j)) =
          ((if ∑ j, τ j = 0 then ∏ j : Fin k, lm j (τ j) else 0) / bpFactorPartition lm) *
            Real.log (bpFactorPartition lm) := fun τ ↦
      dirac_reweight_sum (fun h ↦ by
        push Not at h; obtain ⟨j, hj⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]; split_ifs <;> simp) _
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
    have hden : (∑ τ : Fin k → ZMod 2, if ∑ j, τ j = 0 then ∏ j : Fin k, lm j (τ j) else 0) =
        bpFactorPartition lm := by simp [bpFactorPartition_apply, bpFactorUnnorm_apply]
    rw [hden]
    by_cases hz : bpFactorPartition lm = 0
    · rw [hz, zero_div, zero_mul, Real.log_zero]
    · rw [div_self hz, one_mul]
  have hedge : phiIntEdgeTerm Prs Qrs Measure.dirac Measure.dirac =
      rsEdgeFreeEnergyTerm Prs Qrs := by
    rw [phiIntEdgeTerm_apply, rsEdgeFreeEnergyTerm_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq ↦ ?_)
    have hterm : ∀ σ : ZMod 2, (pq.1 σ * pq.2 σ / bpEdgeNorm pq.1 pq.2) *
        ∫ mh : SpinMsg × SpinMsg, Real.log (bpEdgeNorm mh.1 mh.2)
          ∂((reweightMsgMeasure (Measure.dirac pq.1) σ).prod
            (reweightMsgMeasure (Measure.dirac pq.2) σ)) =
        (pq.1 σ * pq.2 σ / bpEdgeNorm pq.1 pq.2) * Real.log (bpEdgeNorm pq.1 pq.2) := fun σ ↦ by
      by_cases h1 : pq.1 σ = 0
      · simp [h1]
      · by_cases h2 : pq.2 σ = 0
        · simp [h2]
        · rw [reweightMsgMeasure_dirac_of_ne_zero pq.1 h1,
            reweightMsgMeasure_dirac_of_ne_zero pq.2 h2, Measure.dirac_prod_dirac]; simp
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, ← bpEdgeNorm_apply]
    by_cases hz : bpEdgeNorm pq.1 pq.2 = 0
    · rw [hz, zero_div, zero_mul, Real.log_zero]
    · rw [div_self hz, one_mul]
  rw [phiInt1RSB_apply, rsNegBetaFreeEnergy_apply]; simp_rw [hvar, hfac]; rw [hedge]

/-- On the Dirac RS solution, `complexityXOne = 0` identically (`(220)`). -/
theorem complexityXOne_dirac_eq_zero (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    {Prs Qrs : Measure SpinMsg} [IsProbabilityMeasure Prs] [IsProbabilityMeasure Qrs] :
    complexityXOne lam p dMax kMax β (diracLift Prs) (diracLift Qrs) Prs Qrs
      Measure.dirac Measure.dirac = 0 := by
  rw [complexityXOne_apply, potential1RSB_dirac_eq_rsNegBetaFreeEnergy,
    phiInt1RSB_dirac_eq_rsNegBetaFreeEnergy, sub_self]

/-- On the Dirac RS solution, `internalEnergyXOne` equals `rsInternalEnergy` (`(222)`). -/
theorem internalEnergyXOne_dirac_eq_rsInternalEnergy (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    {Qrs : Measure SpinMsg} :
    internalEnergyXOne lam dMax β Qrs Measure.dirac = rsInternalEnergy lam dMax β Qrs := by
  rw [internalEnergyXOne_apply, rsInternalEnergy_apply]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun lhm ↦ ?_)
  exact dirac_bpVar_reweight_sum β (spinOfBit y) lhm (rsVarEnergyIntegrand β (spinOfBit y))
    (fun hz ↦ by rw [rsVarEnergyIntegrand_apply, hz, div_zero])

/-- On the Dirac RS solution, `internalDistortionXOne` equals `rsDistortion` (`(222)`). -/
theorem internalDistortionXOne_dirac_eq_rsDistortion (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    {Qrs : Measure SpinMsg} :
    internalDistortionXOne lam dMax β Qrs Measure.dirac = rsDistortion lam dMax β Qrs := by
  rw [internalDistortionXOne_apply, rsDistortion_apply,
    internalEnergyXOne_dirac_eq_rsInternalEnergy]

private lemma bpVar_reweight_sum_rsVarEnergyIntegrand (β : ℝ) {s : ℝ} (hs : |s| ≤ 1) {d : ℕ}
    {lhm : Fin d → SpinMsg} {Q : Fin d → Measure SpinMsg}
    (hprob : ∀ a, IsProbabilityMeasure (Q a))
    (hsupp : ∀ a, ∀ᵐ m ∂(Q a), IsProbDist m) (hmean : ∀ a, meanMsg (Q a) = lhm a) :
    (∑ σ : ZMod 2, (bpVarUnnorm β s lhm σ / bpVarNorm β s lhm) *
      ∫ hm : Fin d → SpinMsg, rsVarEnergyIntegrand β s hm
        ∂(Measure.pi fun a ↦ reweightMsgMeasure (Q a) σ)) = rsVarEnergyIntegrand β s lhm := by
  have hlhm : ∀ a, IsProbDist (lhm a) := fun a ↦ hmean a ▸ isProbDist_meanMsg (hsupp a)
  rcases eq_or_lt_of_le (bpVarNorm_nonneg β s fun a x ↦ (hlhm a).nonneg x) with h0 | hpos
  · rw [rsVarEnergyIntegrand_apply, ← h0, div_zero]
    exact Finset.sum_eq_zero fun σ _ ↦ by rw [div_zero, zero_mul]
  · have hterm : ∀ σ : ZMod 2, (bpVarUnnorm β s lhm σ / bpVarNorm β s lhm) *
        ∫ hm : Fin d → SpinMsg, rsVarEnergyIntegrand β s hm
          ∂(Measure.pi fun a ↦ reweightMsgMeasure (Q a) σ) =
        (1 / bpVarNorm β s lhm) * ∫ hm : Fin d → SpinMsg,
          bpVarUnnorm β s hm σ * rsVarEnergyIntegrand β s hm ∂(Measure.pi Q) := fun σ ↦ by
      by_cases hall : ∀ a : Fin d, 0 < lhm a σ
      · have hrew_prob : ∀ a, IsProbabilityMeasure (reweightMsgMeasure (Q a) σ) := fun a ↦
          isProbabilityMeasure_reweightMsgMeasure (hsupp a) (by rw [hmean a]; exact hall a)
        have hpi : (Measure.pi fun a ↦ reweightMsgMeasure (Q a) σ) =
            (Measure.pi Q).withDensity fun hm ↦
              ∏ a : Fin d, ENNReal.ofReal (hm a σ / meanMsg (Q a) σ) := by
          simp_rw [reweightMsgMeasure_apply]
          exact TauCeti.pi_withDensity Q fun a ↦
            ENNReal.measurable_ofReal.comp ((measurable_pi_apply σ).div_const _)
        have hdens_meas : Measurable fun hm : Fin d → SpinMsg ↦
            ∏ a : Fin d, ENNReal.ofReal (hm a σ / meanMsg (Q a) σ) :=
          Finset.measurable_fun_prod _ fun a _ ↦ ENNReal.measurable_ofReal.comp
            (((measurable_pi_apply σ).comp (measurable_pi_apply a)).div_const _)
        rw [hpi, integral_withDensity_eq_integral_toReal_smul hdens_meas
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top),
          div_eq_mul_one_div, mul_comm (bpVarUnnorm β s lhm σ), mul_assoc, ← integral_const_mul]
        congr 1; refine integral_congr_ae ?_
        have hprod_pos : 0 < ∏ a : Fin d, lhm a σ := Finset.prod_pos fun a _ ↦ hall a
        filter_upwards [ae_pi_isProbDist hsupp] with hm hhm
        rw [smul_eq_mul, ENNReal.toReal_prod]
        have htr : (∏ a : Fin d, (ENNReal.ofReal (hm a σ / meanMsg (Q a) σ)).toReal) =
            (∏ a : Fin d, hm a σ) / ∏ a : Fin d, lhm a σ := by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun a _ ↦ by
            rw [hmean a, ENNReal.toReal_ofReal (div_nonneg ((hhm a).nonneg σ) (hall a).le)]
        rw [htr, bpVarUnnorm_apply, bpVarUnnorm_apply]; field_simp [hprod_pos.ne']
      · push Not at hall; obtain ⟨a₀, ha₀⟩ := hall
        have ha₀0 : lhm a₀ σ = 0 := le_antisymm ha₀ ((hlhm a₀).nonneg σ)
        have hu0 : bpVarUnnorm β s lhm σ = 0 := by
          rw [bpVarUnnorm_apply, Finset.prod_eq_zero (Finset.mem_univ a₀) ha₀0, mul_zero]
        have hint0 : Integrable (fun m : SpinMsg ↦ m σ) (Q a₀) :=
          Integrable.of_bound (measurable_pi_apply σ).aestronglyMeasurable 1
            ((hsupp a₀).mono fun m hm ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg σ)]; exact hm.le_one σ)
        have hzero : (fun m : SpinMsg ↦ m σ) =ᵐ[Q a₀] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae ((hsupp a₀).mono fun m hm ↦ hm.nonneg σ) hint0).mp
            (by rw [← meanMsg_apply, hmean a₀, ha₀0])
        have hzero_pi : ∀ᵐ hm : Fin d → SpinMsg ∂(Measure.pi Q),
            bpVarUnnorm β s hm σ * rsVarEnergyIntegrand β s hm = 0 := by
          filter_upwards [(measurePreserving_eval Q a₀).quasiMeasurePreserving.ae hzero] with hm h
          change hm a₀ σ = 0 at h
          rw [bpVarUnnorm_apply, Finset.prod_eq_zero (Finset.mem_univ a₀) h, mul_zero, zero_mul]
        rw [hu0, zero_div, zero_mul, integral_congr_ae hzero_pi, integral_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum]
    have hint_prod : ∀ σ : ZMod 2, Integrable
        (fun hm : Fin d → SpinMsg ↦ bpVarUnnorm β s hm σ * rsVarEnergyIntegrand β s hm)
        (Measure.pi Q) := fun σ ↦ by
      have hm_prod : Measurable fun hm : Fin d → SpinMsg ↦
          bpVarUnnorm β s hm σ * rsVarEnergyIntegrand β s hm :=
        (measurable_bpVarUnnorm β s d σ).mul (measurable_rsVarEnergyIntegrand β s d)
      refine Integrable.of_bound hm_prod.aestronglyMeasurable (Real.exp (β * s * spinOfBit σ)) ?_
      filter_upwards [ae_pi_isProbDist hsupp] with hm hhm
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bpVarUnnorm_nonneg β s
        (fun a x ↦ (hhm a).nonneg x) σ)]
      have hu_le : bpVarUnnorm β s hm σ ≤ Real.exp (β * s * spinOfBit σ) := by
        rw [bpVarUnnorm_apply]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Finset.prod_le_one₀
          (fun a _ ↦ (hhm a).nonneg σ) fun a _ ↦ (hhm a).le_one σ)
      calc bpVarUnnorm β s hm σ * |rsVarEnergyIntegrand β s hm|
          ≤ bpVarUnnorm β s hm σ * 1 := mul_le_mul_of_nonneg_left
            (abs_rsVarEnergyIntegrand_le_one β hs fun a x ↦ (hhm a).nonneg x)
            (bpVarUnnorm_nonneg β s (fun a x ↦ (hhm a).nonneg x) σ)
        _ ≤ Real.exp (β * s * spinOfBit σ) := by linarith
    rw [← integral_finsetSum _ fun σ _ ↦ hint_prod σ]
    have hae_cancel : (fun hm : Fin d → SpinMsg ↦
        ∑ σ : ZMod 2, bpVarUnnorm β s hm σ * rsVarEnergyIntegrand β s hm) =ᵐ[Measure.pi Q]
        fun hm ↦ ∑ σ : ZMod 2, s * spinOfBit σ * bpVarUnnorm β s hm σ := by
      filter_upwards [ae_pi_isProbDist hsupp] with hm hhm
      rw [← Finset.sum_mul, ← bpVarNorm_apply, rsVarEnergyIntegrand_apply]
      by_cases hnm : bpVarNorm β s hm = 0
      · have hall0 : ∀ σ : ZMod 2, bpVarUnnorm β s hm σ = 0 := fun σ ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
            bpVarUnnorm_nonneg β s (fun a x ↦ (hhm a).nonneg x) z).mp
            (by rw [← bpVarNorm_apply, hnm]) σ (Finset.mem_univ σ)
        rw [hnm, zero_mul]; exact (Finset.sum_eq_zero fun σ _ ↦ by rw [hall0 σ, mul_zero]).symm
      · exact mul_div_cancel₀ _ hnm
    rw [integral_congr_ae hae_cancel, integral_finsetSum _ fun σ _ ↦ by
      simp_rw [bpVarUnnorm_apply, ← mul_assoc]
      exact (integrable_pi_eval_prod_vec hsupp (fun _ ↦ σ)).const_mul _]
    have hsum_eq : (∑ σ : ZMod 2, ∫ hm : Fin d → SpinMsg,
        s * spinOfBit σ * bpVarUnnorm β s hm σ ∂(Measure.pi Q)) =
        ∑ σ : ZMod 2, s * spinOfBit σ * bpVarUnnorm β s lhm σ := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp_rw [bpVarUnnorm_apply, ← mul_assoc]
      rw [integral_const_mul, integral_fintype_prod_eq_prod fun a (m : SpinMsg) ↦ m σ]
      simp_rw [← meanMsg_apply, hmean]
    rw [hsum_eq, rsVarEnergyIntegrand_apply, one_div_mul_eq_div]

/-- General `x = 1` internal energy identity (`(222)`): for any mean-consistent conditional kernel
`condQ` over `IsProbDist`, `internalEnergyXOne` equals `rsInternalEnergy`. -/
theorem internalEnergyXOne_eq_rsInternalEnergy (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    {Qrs : Measure SpinMsg} [IsProbabilityMeasure Qrs] {condQ : SpinMsg → Measure SpinMsg}
    (hcond : ∀ᵐ lhm ∂Qrs, IsProbabilityMeasure (condQ lhm) ∧
      (∀ᵐ m ∂(condQ lhm), IsProbDist m) ∧ meanMsg (condQ lhm) = lhm) :
    internalEnergyXOne lam dMax β Qrs condQ = rsInternalEnergy lam dMax β Qrs := by
  rw [internalEnergyXOne_apply, rsInternalEnergy_apply]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have hs : |spinOfBit y| ≤ 1 := by rcases zmod2_cases y with rfl | rfl <;> simp
  congr 1; refine integral_congr_ae ?_
  have hae : ∀ᵐ lhm : Fin d → SpinMsg ∂(Measure.pi fun _ : Fin d ↦ Qrs), ∀ a : Fin d,
      IsProbabilityMeasure (condQ (lhm a)) ∧ (∀ᵐ m ∂(condQ (lhm a)), IsProbDist m) ∧
      meanMsg (condQ (lhm a)) = lhm a :=
    ae_all_iff.mpr fun a ↦
      (measurePreserving_eval (fun _ : Fin d ↦ Qrs) a).quasiMeasurePreserving.ae hcond
  filter_upwards [hae] with lhm hlhm
  exact bpVar_reweight_sum_rsVarEnergyIntegrand β hs (fun a ↦ (hlhm a).1) (fun a ↦ (hlhm a).2.1)
    (fun a ↦ (hlhm a).2.2)

/-- General `x = 1` internal distortion identity (`(222)`): for any mean-consistent conditional
kernel `condQ` over `IsProbDist`, `internalDistortionXOne` equals `rsDistortion`. -/
theorem internalDistortionXOne_eq_rsDistortion (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    {Qrs : Measure SpinMsg} [IsProbabilityMeasure Qrs] {condQ : SpinMsg → Measure SpinMsg}
    (hcond : ∀ᵐ lhm ∂Qrs, IsProbabilityMeasure (condQ lhm) ∧
      (∀ᵐ m ∂(condQ lhm), IsProbDist m) ∧ meanMsg (condQ lhm) = lhm) :
    internalDistortionXOne lam dMax β Qrs condQ = rsDistortion lam dMax β Qrs := by
  rw [internalDistortionXOne_apply, rsDistortion_apply,
    internalEnergyXOne_eq_rsInternalEnergy lam dMax β hcond]

end XOneSimplifications

/-! ### 4. Overlaps `q_0`, `q_1` and Refutation of `(204)` -/

section OverlapsAndEq204

/-- Local spin magnetization `∑_σ σ m(σ) = m(0) - m(1)`. -/
def spinMag (m : SpinMsg) : ℝ := ∑ σ : ZMod 2, spinOfBit σ * m σ
/-- Definitional unfolding of `spinMag`. -/
theorem spinMag_def : spinMag = fun m : SpinMsg ↦ ∑ σ : ZMod 2, spinOfBit σ * m σ := by rfl
/-- Pointwise evaluation of `spinMag`. -/
@[simp, grind =] theorem spinMag_apply (m : SpinMsg) :
    spinMag m = ∑ σ : ZMod 2, spinOfBit σ * m σ := by rfl

/-- `spinMag m = m 0 - m 1`. -/
theorem spinMag_eq_sub (m : SpinMsg) : spinMag m = m 0 - m 1 := by
  rw [spinMag_apply, zmod2_sum_univ]; simp; ring

/-- Uniform bound `|spinMag m| ≤ 1` for probability laws `m`. -/
theorem abs_spinMag_le_one {m : SpinMsg} (hm : IsProbDist m) : |spinMag m| ≤ 1 := by
  rw [spinMag_eq_sub, abs_le]
  have hsum : m 0 + m 1 = 1 := by simpa [zmod2_sum_univ] using hm.sum_eq_one
  exact ⟨by linarith [hm.nonneg 0, hm.nonneg 1], by linarith [hm.nonneg 0, hm.nonneg 1]⟩

private lemma measurable_spinMag : Measurable spinMag := by
  simp_rw [spinMag_def]
  exact Finset.measurable_fun_sum _ fun σ _ ↦ (measurable_pi_apply σ).const_mul _

/-- Inter-state overlap `q_0 = ∫ (∑_σ σ \bar{m}(σ))^2 dP^{rs}(\bar{m})` (`(200)`). -/
noncomputable def overlapQ0 (Prs : Measure SpinMsg) : ℝ :=
  ∫ mBar : SpinMsg, (spinMag mBar) ^ 2 ∂Prs
/-- Definitional unfolding of `overlapQ0`. -/
theorem overlapQ0_def : overlapQ0 = fun Prs : Measure SpinMsg ↦
    ∫ mBar : SpinMsg, (spinMag mBar) ^ 2 ∂Prs := by rfl
/-- Pointwise evaluation of `overlapQ0`. -/
@[simp, grind =] theorem overlapQ0_apply (Prs : Measure SpinMsg) :
    overlapQ0 Prs = ∫ mBar : SpinMsg, (spinMag mBar) ^ 2 ∂Prs := by rfl

/-- Intra-state overlap
`q_1 = ∫ dP^{rs}(\bar{m}) ∑_σ σ \bar{m}(σ) ∫ dP_σ(m | \bar{m}) (∑_σ' σ' m(σ'))` (`(201)`). -/
noncomputable def overlapQ1 (Prs : Measure SpinMsg) (condP : SpinMsg → Measure SpinMsg) : ℝ :=
  ∫ mBar : SpinMsg, ∑ σ : ZMod 2, spinOfBit σ * mBar σ *
      ∫ m : SpinMsg, spinMag m ∂(reweightMsgMeasure (condP mBar) σ) ∂Prs
/-- Definitional unfolding of `overlapQ1`. -/
theorem overlapQ1_def :
    overlapQ1 = fun (Prs : Measure SpinMsg) (condP : SpinMsg → Measure SpinMsg) ↦
      ∫ mBar : SpinMsg, ∑ σ : ZMod 2, spinOfBit σ * mBar σ *
        ∫ m : SpinMsg, spinMag m ∂(reweightMsgMeasure (condP mBar) σ) ∂Prs := by rfl
/-- Pointwise evaluation of `overlapQ1`. -/
@[simp, grind =] theorem overlapQ1_apply (Prs : Measure SpinMsg)
    (condP : SpinMsg → Measure SpinMsg) : overlapQ1 Prs condP =
      ∫ mBar : SpinMsg, ∑ σ : ZMod 2, spinOfBit σ * mBar σ *
        ∫ m : SpinMsg, spinMag m ∂(reweightMsgMeasure (condP mBar) σ) ∂Prs := by rfl

/-- Algebraic simplification of `overlapQ1` (`(201)`) to `∫ ∫ (spinMag m)^2 d(condP mBar) dPrs`.
-/
theorem overlapQ1_eq_integral_sq (Prs : Measure SpinMsg) (condP : SpinMsg → Measure SpinMsg)
    (hcond : ∀ᵐ mBar ∂Prs, IsProbabilityMeasure (condP mBar) ∧
      (∀ᵐ m ∂(condP mBar), IsProbDist m) ∧ meanMsg (condP mBar) = mBar) :
    overlapQ1 Prs condP =
      ∫ mBar : SpinMsg, (∫ m : SpinMsg, (spinMag m) ^ 2 ∂(condP mBar)) ∂Prs := by
  rw [overlapQ1_apply]; refine integral_congr_ae ?_
  filter_upwards [hcond] with mBar ⟨hprob, hsupp, hmean⟩
  have hterm : ∀ σ : ZMod 2, spinOfBit σ * mBar σ *
      ∫ m : SpinMsg, spinMag m ∂(reweightMsgMeasure (condP mBar) σ) =
      ∫ m : SpinMsg, spinOfBit σ * m σ * spinMag m ∂(condP mBar) := fun σ ↦ by
    have hmb : mBar σ = meanMsg (condP mBar) σ := congrFun hmean.symm σ
    rw [hmb, mul_assoc, meanMsg_mul_integral_reweightMsgMeasure hsupp σ, ← integral_const_mul]
    congr 1; ext m; ring
  simp_rw [hterm]
  have hint : ∀ σ : ZMod 2,
      Integrable (fun m : SpinMsg ↦ spinOfBit σ * m σ * spinMag m) (condP mBar) := fun σ ↦ by
    refine Integrable.of_bound
      ((((measurable_pi_apply σ).const_mul _).mul measurable_spinMag).aestronglyMeasurable) 1
      (hsupp.mono fun m hm ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hm.nonneg σ)]
    have hs : |spinOfBit σ| = 1 := by rcases zmod2_cases σ with rfl | rfl <;> simp
    rw [hs, one_mul]
    calc m σ * |spinMag m| ≤ 1 * |spinMag m| :=
          mul_le_mul_of_nonneg_right (hm.le_one σ) (abs_nonneg _)
      _ ≤ 1 := by linarith [abs_spinMag_le_one hm]
  rw [← integral_finsetSum _ fun σ _ ↦ hint σ]
  congr 1; ext m; rw [← Finset.sum_mul, ← spinMag_apply, sq]

/-- Exact overlap ordering `q_0 ≤ q_1` (variance nonnegativity), refuting the reversed inequality
`q_0 > q_1` in `cavity_method_equations.tex:204` while confirming `q_1 - q_0 > 0` in
`cavity_method_results.tex:67`. -/
theorem overlapQ0_le_overlapQ1 {Prs : Measure SpinMsg} {condP : SpinMsg → Measure SpinMsg}
    (hcond : ∀ᵐ mBar ∂Prs, IsProbabilityMeasure (condP mBar) ∧
      (∀ᵐ m ∂(condP mBar), IsProbDist m) ∧ meanMsg (condP mBar) = mBar)
    (hint0 : Integrable (fun mBar : SpinMsg ↦ (spinMag mBar) ^ 2) Prs)
    (hint1 : Integrable (fun mBar : SpinMsg ↦ ∫ m : SpinMsg, (spinMag m) ^ 2 ∂(condP mBar)) Prs) :
    overlapQ0 Prs ≤ overlapQ1 Prs condP := by
  rw [overlapQ0_apply, overlapQ1_eq_integral_sq Prs condP hcond]
  refine integral_mono_ae hint0 hint1 ?_
  filter_upwards [hcond] with mBar ⟨hprob, hsupp, hmean⟩
  let μ := spinMag mBar
  have hμ : ∫ m : SpinMsg, spinMag m ∂(condP mBar) = μ := by
    dsimp [μ]; conv_rhs => rw [← hmean, spinMag_apply]
    have hint : ∀ σ : ZMod 2, Integrable (fun m : SpinMsg ↦ spinOfBit σ * m σ) (condP mBar) :=
      fun σ ↦ Integrable.of_bound ((measurable_pi_apply σ).const_mul _).aestronglyMeasurable 1
        (hsupp.mono fun m hm ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm.nonneg σ)]
          have hs : |spinOfBit σ| = 1 := by rcases zmod2_cases σ with rfl | rfl <;> simp
          rw [hs, one_mul]; exact hm.le_one σ)
    simp only [meanMsg_apply, ← integral_const_mul]
    rw [← integral_finsetSum _ fun σ _ ↦ hint σ]
    simp_rw [← spinMag_apply]
  have hint_m : Integrable spinMag (condP mBar) :=
    Integrable.of_bound measurable_spinMag.aestronglyMeasurable 1
      (hsupp.mono fun m hm ↦ abs_spinMag_le_one hm)
  have hint_sq : Integrable (fun m : SpinMsg ↦ (spinMag m) ^ 2) (condP mBar) :=
    Integrable.of_bound (measurable_spinMag.pow_const 2).aestronglyMeasurable 1
      (hsupp.mono fun m hm ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        calc spinMag m ^ 2 = |spinMag m| ^ 2 := (sq_abs _).symm
          _ ≤ 1 ^ 2 := by gcongr; exact abs_spinMag_le_one hm
          _ = 1 := one_pow 2)
  have hvar_nn : 0 ≤ ∫ m : SpinMsg, (spinMag m - μ) ^ 2 ∂(condP mBar) :=
    integral_nonneg fun m ↦ sq_nonneg _
  have hvar_eq : (∫ m : SpinMsg, (spinMag m - μ) ^ 2 ∂(condP mBar)) =
      (∫ m : SpinMsg, (spinMag m) ^ 2 ∂(condP mBar)) - μ ^ 2 := by
    have hexp : (fun m : SpinMsg ↦ (spinMag m - μ) ^ 2) =
        fun m ↦ (spinMag m) ^ 2 - 2 * μ * spinMag m + μ ^ 2 := by ext m; ring
    have hsub : Integrable (fun m : SpinMsg ↦ (spinMag m) ^ 2 - 2 * μ * spinMag m) (condP mBar) :=
      hint_sq.sub (hint_m.const_mul (2 * μ))
    rw [hexp, integral_add hsub (integrable_const _), integral_sub hint_sq (hint_m.const_mul _),
      integral_const_mul, hμ, integral_const]; simp; ring
  linarith

/-- On the trivial RS solution `condP = Measure.dirac`, `q_0 = q_1` identically (`(204)`). -/
theorem overlapQ0_eq_overlapQ1_of_dirac (Prs : Measure SpinMsg) :
    overlapQ0 Prs = overlapQ1 Prs Measure.dirac := by
  rw [overlapQ0_apply, overlapQ1_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun mBar ↦ ?_)
  have hterm : ∀ σ : ZMod 2, spinOfBit σ * mBar σ *
      ∫ m : SpinMsg, spinMag m ∂(reweightMsgMeasure (Measure.dirac mBar) σ) =
      spinOfBit σ * mBar σ * spinMag mBar := fun σ ↦ by
    by_cases h0 : mBar σ = 0
    · simp [h0]
    · rw [reweightMsgMeasure_dirac_of_ne_zero mBar h0,
        integral_dirac' _ _ measurable_spinMag.stronglyMeasurable]
  simp_rw [hterm, ← Finset.sum_mul, ← spinMag_apply, sq]

/-- Concrete bimodal population witness refuting `q_0 > q_1` (`cavity_method_equations.tex:204`):
with `P^{rs} = δ_{(1/2, 1/2)}` and
`P(· | (1/2, 1/2)) = (1/2) δ_{(3/4, 1/4)} + (1/2) δ_{(1/4, 3/4)}`,
every standing hypothesis holds and `q_0 = 0 < 1 / 4 = q_1`. -/
theorem exists_strict_overlap_disproving_eq204 :
    ∃ (Prs : Measure SpinMsg) (condP : SpinMsg → Measure SpinMsg),
      IsProbabilityMeasure Prs ∧ (∀ᵐ mBar ∂Prs, IsProbDist mBar) ∧
      (∀ mBar, IsProbabilityMeasure (condP mBar)) ∧
      (∀ mBar, ∀ᵐ m ∂(condP mBar), IsProbDist m) ∧
      (∀ᵐ mBar ∂Prs, meanMsg (condP mBar) = mBar) ∧
      overlapQ0 Prs = 0 ∧ overlapQ1 Prs condP = 1 / 4 ∧
      overlapQ0 Prs < overlapQ1 Prs condP := by
  let mPlus : SpinMsg := fun σ ↦ if σ = 0 then 3 / 4 else 1 / 4
  let mMinus : SpinMsg := fun σ ↦ if σ = 0 then 1 / 4 else 3 / 4
  have hmPlus : IsProbDist mPlus := isProbDist_iff.mpr
    ⟨fun σ ↦ by rcases zmod2_cases σ with rfl | rfl <;> norm_num [mPlus],
     by rw [zmod2_sum_univ]; norm_num [mPlus]⟩
  have hmMinus : IsProbDist mMinus := isProbDist_iff.mpr
    ⟨fun σ ↦ by rcases zmod2_cases σ with rfl | rfl <;> norm_num [mMinus],
     by rw [zmod2_sum_univ]; norm_num [mMinus]⟩
  let muMix : Measure SpinMsg :=
    ENNReal.ofReal (1 / 2) • Measure.dirac mPlus + ENNReal.ofReal (1 / 2) • Measure.dirac mMinus
  have hmuMix_prob : IsProbabilityMeasure muMix := ⟨by
    change (ENNReal.ofReal (1 / 2) • Measure.dirac mPlus +
      ENNReal.ofReal (1 / 2) • Measure.dirac mMinus) Set.univ = 1
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hmuMix_supp : ∀ᵐ m ∂muMix, IsProbDist m := by
    rw [ae_iff]
    change (ENNReal.ofReal (1 / 2) • Measure.dirac mPlus +
      ENNReal.ofReal (1 / 2) • Measure.dirac mMinus) {m : SpinMsg | IsProbDist m}ᶜ = 0
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ measurableSet_isProbDist.compl,
      Measure.dirac_apply' _ measurableSet_isProbDist.compl,
      Set.indicator_of_notMem (by simpa using hmPlus),
      Set.indicator_of_notMem (by simpa using hmMinus)]; simp
  have hmuMix_mean : meanMsg muMix = halfSpinMsg := by
    ext σ; rw [meanMsg_apply, integral_add_measure, integral_smul_measure, integral_smul_measure]
    · have hid : ∀ x : SpinMsg, (∫ m : SpinMsg, m σ ∂(Measure.dirac x)) = x σ :=
        fun x ↦ integral_dirac' (fun m : SpinMsg ↦ m σ) x (measurable_pi_apply σ).stronglyMeasurable
      rw [hid mPlus, hid mMinus]
      simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
      rcases zmod2_cases σ with rfl | rfl <;> norm_num [mPlus, mMinus]
    · exact Integrable.smul_measure
        (integrable_dirac' (measurable_pi_apply σ).stronglyMeasurable eNorm_lt_top)
        ENNReal.ofReal_lt_top.ne
    · exact Integrable.smul_measure
        (integrable_dirac' (measurable_pi_apply σ).stronglyMeasurable eNorm_lt_top)
        ENNReal.ofReal_lt_top.ne
  have hhalf_meas : MeasurableSet {mBar : SpinMsg | mBar = halfSpinMsg} := by
    have heq : {mBar : SpinMsg | mBar = halfSpinMsg} =
        ⋂ σ : ZMod 2, {mBar : SpinMsg | mBar σ = halfSpinMsg σ} := by ext m; simp [funext_iff]
    exact heq ▸ MeasurableSet.iInter fun σ ↦
      (measurableSet_singleton (halfSpinMsg σ)).preimage (measurable_pi_apply σ)
  have hq0 : overlapQ0 (Measure.dirac halfSpinMsg) = 0 := by
    rw [overlapQ0_apply, integral_dirac' _ _ (measurable_spinMag.pow_const 2).stronglyMeasurable,
      spinMag_eq_sub]; norm_num
  have hq1 : overlapQ1 (Measure.dirac halfSpinMsg) (fun _ ↦ muMix) = 1 / 4 := by
    have hcond : ∀ᵐ mBar ∂(Measure.dirac halfSpinMsg), IsProbabilityMeasure muMix ∧
        (∀ᵐ m ∂muMix, IsProbDist m) ∧ meanMsg muMix = mBar := by
      have hae : ∀ᵐ mBar ∂(Measure.dirac halfSpinMsg), mBar = halfSpinMsg :=
        (ae_dirac_iff hhalf_meas).mpr rfl
      filter_upwards [hae] with mBar hmBar
      exact ⟨hmuMix_prob, hmuMix_supp, hmBar ▸ hmuMix_mean⟩
    rw [overlapQ1_eq_integral_sq (Measure.dirac halfSpinMsg) (fun _ ↦ muMix) hcond]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ (measurable_spinMag.pow_const 2).stronglyMeasurable,
      integral_dirac' _ _ (measurable_spinMag.pow_const 2).stronglyMeasurable]
    · simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
        spinMag_eq_sub, mPlus, mMinus]
      norm_num
    · exact Integrable.smul_measure
        (integrable_dirac' (measurable_spinMag.pow_const 2).stronglyMeasurable eNorm_lt_top)
        ENNReal.ofReal_lt_top.ne
    · exact Integrable.smul_measure
        (integrable_dirac' (measurable_spinMag.pow_const 2).stronglyMeasurable eNorm_lt_top)
        ENNReal.ofReal_lt_top.ne
  refine ⟨Measure.dirac halfSpinMsg, fun _ ↦ muMix, inferInstance,
    (ae_dirac_iff measurableSet_isProbDist).mpr isProbDist_halfSpinMsg, fun _ ↦ hmuMix_prob,
    fun _ ↦ hmuMix_supp, ?_, hq0, hq1, by linarith⟩
  have hae : ∀ᵐ mBar ∂(Measure.dirac halfSpinMsg), mBar = halfSpinMsg :=
    (ae_dirac_iff hhalf_meas).mpr rfl
  filter_upwards [hae] with mBar hmBar
  exact hmBar ▸ hmuMix_mean

end OverlapsAndEq204

end Papers.arxiv_2207_00504
