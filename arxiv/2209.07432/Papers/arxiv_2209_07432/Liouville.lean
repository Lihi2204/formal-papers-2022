module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Covella, Giovanni Fantuzzi,
   "Uncertainty propagation for nonlinear dynamics: A polynomial optimization approach",
   arXiv:2209.07432, https://arxiv.org/abs/2209.07432, DOI:
   https://doi.org/10.23919/ACC55779.2023.10156169. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2209_07432.Defs
public import Papers.arxiv_2209_07432.LiouvilleSetup
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Ultrafilter
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint

/-!
# Converse Liouville Characterization and Occupation-Measure Equivalence

This module proves the converse half of Section 5.1 of Covella and Fantuzzi (`arXiv:2209.07432`)
under standard Lean axioms:

- Time-marginal identification of any `μ ∈ massMeasuresOn T ([0, T] × X)` satisfying
  `IsRelaxedMeasuresIdentity f T lam mu nu` with
  Lebesgue measure on `[0, T]` via polynomial test functions `t^{k+1}` and Weierstrass
  approximation.
- Disintegration of `μ` via `MeasureTheory.exists_isFiberwiseDisintegration`, construction of a
  narrowly continuous probability-measure curve `μ_t : [0, T] → Prob(X)` solving
  `TauCeti.IsContinuityEquation` with endpoint identifications `μ_0 = lam` and `μ_T = nu`.
- Uniqueness along the cutoff flow (`MeasureTheory.eq_map_flow_of_isContinuityEquation`), yielding
  `nu = pushforwardCurve f lam T` and equivalence of the primal and occupation-measure problems
  `primalMaxExpectation = primalMeasureMaxExpectation`.

## Main declarations

- `Papers.arxiv_2209_07432.liouville_characterization`: converse characterization
  `\label{lemma:liouville-characterization}`.
- `Papers.arxiv_2209_07432.pushforward_of_isRelaxedMeasuresIdentity`: flow identification
  `nu = pushforwardCurve f lam T` from `IsRelaxedMeasuresIdentity`.
- `Papers.arxiv_2209_07432.max_expectation_measures`: equivalence
  `\label{prop:max-expectation-measures}`.

## Source correspondence

- `\label{lemma:liouville-characterization}` (`Sections/05-proofs.tex:111–142`):
  `liouville_characterization`, `pushforward_of_isRelaxedMeasuresIdentity`.
- `\label{prop:max-expectation-measures}` (`Sections/05-proofs.tex:147–167`):
  `max_expectation_measures`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2209_07432

section TimeMarginal

variable {n : ℕ}

private lemma comap_map_subtypeVal_Icc {T : ℝ} (ν : FiniteMeasure ℝ)
    (hsupp : (ν : Measure ℝ) (Icc 0 T)ᶜ = 0) :
    (ν.comap (Subtype.val : ↥(Icc 0 T) → ℝ)).map Subtype.val = ν := by
  let f : ↥(Icc 0 T) → ℝ := Subtype.val
  have hf : IsClosedEmbedding f := IsClosedEmbedding.subtypeVal isClosed_Icc
  ext s hs
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply hf.continuous.measurable hs,
    FiniteMeasure.toMeasure_comap, Measure.comap_apply f Subtype.val_injective
      (fun t ht ↦ hf.measurableEmbedding.measurableSet_image' ht) (ν : Measure ℝ)
      (hf.continuous.measurable hs), image_preimage_eq_inter_range, Subtype.range_val,
    ← Measure.restrict_apply hs]
  congr 1
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hsupp)

private lemma timeMarginal_eq_volume_restrict_Icc
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {lam nu : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {mu : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hmu : mu ∈ massMeasuresOn T (Icc 0 T ×ˢ X))
    (hid : IsRelaxedMeasuresIdentity f T lam mu nu) :
    (mu : Measure (ℝ × EuclideanSpace ℝ (Fin n))).map Prod.fst = volume.restrict (Icc 0 T) := by
  let muM : Measure (ℝ × EuclideanSpace ℝ (Fin n)) := mu
  have hsupp_mu : muM (Icc 0 T ×ˢ X)ᶜ = 0 := (mem_massMeasuresOn_iff.mp hmu).2
  have hsupp_fst : (muM.map Prod.fst) (Icc 0 T)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc.compl]
    exact measure_mono_null (t := (Icc 0 T ×ˢ X)ᶜ) (fun p hp hmem ↦ hp hmem.1) hsupp_mu
  have hmem_fst : ∀ᵐ t ∂(muM.map Prod.fst), t ∈ Icc 0 T := mem_ae_iff.mpr hsupp_fst
  have hmom : ∀ k : ℕ, ∫ t : ℝ, t ^ k ∂(muM.map Prod.fst) = ∫ t in Icc 0 T, t ^ k := by
    intro k
    let v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ p.1 ^ (k + 1)
    have hv_cd : ContDiff ℝ 1 v := contDiff_fst.pow (k + 1)
    have hv_lie : ∀ t x, lieDerivative f v t x = (k + 1 : ℝ) * t ^ k := fun t x ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) ((k + 1 : ℝ) * t ^ k) t := by
        simpa using hasDerivAt_pow (k + 1) t
      have hg : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ t ^ (k + 1)) x = 0 := by
        rw [gradient]
        simp
      rw [lieDerivative_def, hd.deriv, hg, inner_zero_right, add_zero]
    have hrel := hid v hv_cd
    simp_rw [hv_lie] at hrel
    have hconst_int : ∫ p : ℝ × EuclideanSpace ℝ (Fin n), (k + 1 : ℝ) * p.1 ^ k ∂muM =
        (k + 1 : ℝ) * ∫ t : ℝ, t ^ k ∂(muM.map Prod.fst) := by
      rw [integral_const_mul, integral_map measurable_fst.aemeasurable
        (continuous_pow k).aestronglyMeasurable]
    have hrhs : ∫ x, v (T, x) ∂(nu : Measure _) - ∫ x, v (0, x) ∂(lam : Measure _) =
        T ^ (k + 1) := by
      simp [v, integral_const, zero_pow (Nat.succ_ne_zero k)]
    rw [hconst_int, hrhs] at hrel
    have hleb : (k + 1 : ℝ) * ∫ t in Icc 0 T, t ^ k = T ^ (k + 1) := by
      rw [← integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ (k + 1)) (f' := fun t : ℝ ↦ (k + 1 : ℝ) * t ^ k)
        (a := 0) (b := T) (fun t _ ↦ by simpa using hasDerivAt_pow (k + 1) t)
        ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 T)
      simpa [zero_pow (Nat.succ_ne_zero k)] using hftc
    have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hk_ne (hrel.trans hleb.symm)
  let ν₁ : FiniteMeasure ℝ := ⟨muM.map Prod.fst, inferInstance⟩
  let ν₂ : FiniteMeasure ℝ := ⟨volume.restrict (Icc 0 T), ⟨by simp⟩⟩
  let μ₁ : FiniteMeasure ↥(Icc 0 T) := ν₁.comap Subtype.val
  let μ₂ : FiniteMeasure ↥(Icc 0 T) := ν₂.comap Subtype.val
  have hsupp₂ : (ν₂ : Measure ℝ) (Icc 0 T)ᶜ = 0 := by
    dsimp [ν₂]
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hmap₁ : μ₁.map Subtype.val = ν₁ := comap_map_subtypeVal_Icc ν₁ hsupp_fst
  have hmap₂ : μ₂.map Subtype.val = ν₂ := comap_map_subtypeVal_Icc ν₂ hsupp₂
  have : CompactSpace ↥(Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hsub_mom : ∀ k : ℕ, ∫ x : ↥(Icc 0 T), (x : ℝ) ^ k ∂(μ₁ : Measure _) =
      ∫ x : ↥(Icc 0 T), (x : ℝ) ^ k ∂(μ₂ : Measure _) := fun k ↦ by
    have h1 : ∫ x : ↥(Icc 0 T), (x : ℝ) ^ k ∂(μ₁ : Measure _) =
        ∫ t : ℝ, t ^ k ∂(ν₁ : Measure _) := by
      conv_rhs => rw [← hmap₁]
      rw [FiniteMeasure.toMeasure_map, integral_map measurable_subtype_coe.aemeasurable
        (continuous_pow k).aestronglyMeasurable]
    have h2 : ∫ x : ↥(Icc 0 T), (x : ℝ) ^ k ∂(μ₂ : Measure _) =
        ∫ t : ℝ, t ^ k ∂(ν₂ : Measure _) := by
      conv_rhs => rw [← hmap₂]
      rw [FiniteMeasure.toMeasure_map, integral_map measurable_subtype_coe.aemeasurable
        (continuous_pow k).aestronglyMeasurable]
    rw [h1, h2]
    exact hmom k
  have hpoly : ∀ p : Polynomial ℝ, ∫ x : ↥(Icc 0 T), p.eval (x : ℝ) ∂(μ₁ : Measure _) =
      ∫ x : ↥(Icc 0 T), p.eval (x : ℝ) ∂(μ₂ : Measure _) := fun p ↦ by
    have hint1 : ∀ i ∈ Finset.range (p.natDegree + 1),
        Integrable (fun x : ↥(Icc 0 T) ↦ p.coeff i * (x : ℝ) ^ i) (μ₁ : Measure _) := fun i _ ↦
      Continuous.integrable_of_compactSpace (by fun_prop)
    have hint2 : ∀ i ∈ Finset.range (p.natDegree + 1),
        Integrable (fun x : ↥(Icc 0 T) ↦ p.coeff i * (x : ℝ) ^ i) (μ₂ : Measure _) := fun i _ ↦
      Continuous.integrable_of_compactSpace (by fun_prop)
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ hint1, integral_finsetSum _ hint2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, hsub_mom i]
  have hμ_eq : μ₁ = μ₂ := by
    refine FiniteMeasure.ext_of_forall_integral_eq fun g ↦ ?_
    have hdiff_zero : |∫ x, g x ∂(μ₁ : Measure _) - ∫ x, g x ∂(μ₂ : Measure _)| = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
      rw [zero_add]
      let M : ℝ := (μ₁.mass : ℝ) + (μ₂.mass : ℝ) + 1
      have hM : 0 < M := by positivity
      let gC : C(↥(Icc 0 T), ℝ) := g.toContinuousMap
      obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 T gC (ε / M) (div_pos hε hM)
      have hp_pt : ∀ x : ↥(Icc 0 T), |p.eval (x : ℝ) - g x| < ε / M := fun x ↦ by
        have hle := ContinuousMap.dist_apply_le_dist (f := p.toContinuousMapOn (Icc 0 T))
          (g := gC) x
        rw [Real.dist_eq] at hle
        rw [← dist_eq_norm] at hp
        exact hle.trans_lt hp
      have hint_g1 : Integrable (fun x ↦ g x) (μ₁ : Measure _) := g.integrable _
      have hint_g2 : Integrable (fun x ↦ g x) (μ₂ : Measure _) := g.integrable _
      have hint_p1 : Integrable (fun x : ↥(Icc 0 T) ↦ p.eval (x : ℝ)) (μ₁ : Measure _) :=
        Continuous.integrable_of_compactSpace (p.continuous.comp continuous_subtype_val)
      have hint_p2 : Integrable (fun x : ↥(Icc 0 T) ↦ p.eval (x : ℝ)) (μ₂ : Measure _) :=
        Continuous.integrable_of_compactSpace (p.continuous.comp continuous_subtype_val)
      have h1 : |∫ x : ↥(Icc 0 T), g x ∂(μ₁ : Measure ↥(Icc 0 T)) -
          ∫ x : ↥(Icc 0 T), p.eval (x : ℝ) ∂(μ₁ : Measure ↥(Icc 0 T))| ≤
          (ε / M) * (μ₁.mass : ℝ) := by
        rw [← integral_sub hint_g1 hint_p1]
        have hbd := norm_integral_le_of_norm_le_const (μ := (μ₁ : Measure ↥(Icc 0 T)))
          (C := ε / M) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact (hp_pt x).le)
        have hm1' : (μ₁ : Measure ↥(Icc 0 T)).real Set.univ = (μ₁.mass : ℝ) := by
          rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
        rw [Real.norm_eq_abs, hm1'] at hbd
        exact hbd
      have h2 : |∫ x : ↥(Icc 0 T), p.eval (x : ℝ) ∂(μ₂ : Measure ↥(Icc 0 T)) -
          ∫ x : ↥(Icc 0 T), g x ∂(μ₂ : Measure ↥(Icc 0 T))| ≤
          (ε / M) * (μ₂.mass : ℝ) := by
        rw [← integral_sub hint_p2 hint_g2]
        have hbd := norm_integral_le_of_norm_le_const (μ := (μ₂ : Measure ↥(Icc 0 T)))
          (C := ε / M) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]
            exact (hp_pt x).le)
        have hm2' : (μ₂ : Measure ↥(Icc 0 T)).real Set.univ = (μ₂.mass : ℝ) := by
          rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
        rw [Real.norm_eq_abs, hm2'] at hbd
        exact hbd
      have htri : |∫ x : ↥(Icc 0 T), g x ∂(μ₁ : Measure ↥(Icc 0 T)) -
            ∫ x : ↥(Icc 0 T), g x ∂(μ₂ : Measure ↥(Icc 0 T))| ≤
          |∫ x : ↥(Icc 0 T), g x ∂(μ₁ : Measure ↥(Icc 0 T)) -
            ∫ x : ↥(Icc 0 T), p.eval (x : ℝ) ∂(μ₁ : Measure ↥(Icc 0 T))| +
          |∫ x : ↥(Icc 0 T), p.eval (x : ℝ) ∂(μ₂ : Measure ↥(Icc 0 T)) -
            ∫ x : ↥(Icc 0 T), g x ∂(μ₂ : Measure ↥(Icc 0 T))| := by
        rw [← hpoly p]
        exact abs_sub_le _ _ _
      calc |∫ x, g x ∂(μ₁ : Measure _) - ∫ x, g x ∂(μ₂ : Measure _)|
          ≤ (ε / M) * (μ₁.mass : ℝ) + (ε / M) * (μ₂.mass : ℝ) := htri.trans (add_le_add h1 h2)
        _ = (ε / M) * ((μ₁.mass : ℝ) + (μ₂.mass : ℝ)) := by ring
        _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε := div_mul_cancel₀ ε hM.ne'
    exact sub_eq_zero.mp (abs_eq_zero.mp hdiff_zero)
  have hν_eq : ν₁ = ν₂ := by rw [← hmap₁, ← hmap₂, hμ_eq]
  exact congrArg FiniteMeasure.toMeasure hν_eq

end TimeMarginal

section TestSeparation

variable {n : ℕ}

private lemma exists_rat_poly_cutoff_approx
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_one : ∀ x ∈ X, χ x = 1)
    (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial (Fin n) ℚ, ∀ x ∈ X,
      |χ x * evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x - g x| < ε := by
  obtain ⟨p, hp⟩ := ShallowNetwork.exists_mvPolynomial_iteratedFDeriv_sub_lt (k := 0) hX
    (contDiff_zero.mpr g.continuous) (half_pos hε)
  have hp_pt : ∀ x ∈ X, |evalStatePoly p x - g x| < ε / 2 := fun x hx ↦ by
    have h0 := hp 0 le_rfl x hx
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← evalStatePoly_def] at h0
  classical
  let boundOf : (Fin n →₀ ℕ) → ℝ := fun m ↦
    max (Classical.choose (hX.exists_bound_of_continuousOn
      (contDiff_evalStatePoly (MvPolynomial.monomial m (1 : ℝ))).continuous.continuousOn)) 1
  have hbound_pos : ∀ m, 0 < boundOf m := fun m ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hbound_le : ∀ m, ∀ x ∈ X,
      |evalStatePoly (MvPolynomial.monomial m (1 : ℝ)) x| ≤ boundOf m := fun m x hx ↦ by
    have hC := Classical.choose_spec (hX.exists_bound_of_continuousOn
      (contDiff_evalStatePoly (MvPolynomial.monomial m (1 : ℝ))).continuous.continuousOn) x hx
    rw [Real.norm_eq_abs] at hC
    exact hC.trans (le_max_left _ 1)
  let N : ℝ := (p.support.card : ℝ) + 1
  have hN : 0 < N := by positivity
  have hrat : ∀ m : Fin n →₀ ℕ,
      ∃ r : ℚ, |(r : ℝ) - p.coeff m| < (ε / 2) / (N * boundOf m) := fun m ↦ by
    let δ : ℝ := (ε / 2) / (N * boundOf m)
    have hδ : 0 < δ := div_pos (half_pos hε) (mul_pos hN (hbound_pos m))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show p.coeff m - δ < p.coeff m + δ by linarith)
    exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose rc hrc using hrat
  let q : MvPolynomial (Fin n) ℚ := ∑ m ∈ p.support, MvPolynomial.monomial m (rc m)
  refine ⟨q, fun x hx ↦ ?_⟩
  rw [hχ_one x hx, one_mul]
  have hmap_q : MvPolynomial.map (algebraMap ℚ ℝ) q =
      ∑ m ∈ p.support, MvPolynomial.monomial m (rc m : ℝ) := by
    simp [q, map_sum, MvPolynomial.map_monomial]
  have hp_sum : p = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := p.as_sum
  have hdiff_eval : evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x - evalStatePoly p x =
      ∑ m ∈ p.support, ((rc m : ℝ) - p.coeff m) *
        evalStatePoly (MvPolynomial.monomial m (1 : ℝ)) x := by
    rw [hmap_q]
    conv_lhs => rhs; rw [hp_sum]
    simp only [evalStatePoly_def, map_sum, MvPolynomial.eval_monomial]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hq_p : |evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x - evalStatePoly p x| <
      ε / 2 := by
    rw [hdiff_eval]
    calc |∑ m ∈ p.support, ((rc m : ℝ) - p.coeff m) *
            evalStatePoly (MvPolynomial.monomial m (1 : ℝ)) x|
        ≤ ∑ m ∈ p.support, |((rc m : ℝ) - p.coeff m) *
            evalStatePoly (MvPolynomial.monomial m (1 : ℝ)) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ p.support, |(rc m : ℝ) - p.coeff m| *
            |evalStatePoly (MvPolynomial.monomial m (1 : ℝ)) x| := by
          simp_rw [abs_mul]
      _ ≤ ∑ m ∈ p.support, ((ε / 2) / (N * boundOf m)) * boundOf m := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul (hrc m).le (hbound_le m x hx)
            (abs_nonneg _) (div_pos (half_pos hε) (mul_pos hN (hbound_pos m))).le
      _ = (p.support.card : ℝ) * ((ε / 2) / N) := by
          have hterm : ∀ m ∈ p.support, ((ε / 2) / (N * boundOf m)) * boundOf m =
              (ε / 2) / N := fun m _ ↦ by
            have hb : boundOf m ≠ 0 := (hbound_pos m).ne'
            field_simp [hb]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      _ < N * ((ε / 2) / N) := mul_lt_mul_of_pos_right (lt_add_one _) (div_pos (half_pos hε) hN)
      _ = ε / 2 := mul_div_cancel₀ _ hN.ne'
  calc |evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x - g x|
      ≤ |evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x - evalStatePoly p x| +
          |evalStatePoly p x - g x| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hq_p (hp_pt x hx)
    _ = ε := add_halves ε

private lemma finMeasure_eq_of_forall_rat_poly_integral_eq
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_one : ∀ x ∈ X, χ x = 1)
    {σ₁ σ₂ : FiniteMeasure (EuclideanSpace ℝ (Fin n))}
    (hm₁ : σ₁.mass ≤ 1) (hs₁ : (σ₁ : Measure _) Xᶜ = 0)
    (hm₂ : σ₂.mass ≤ 1) (hs₂ : (σ₂ : Measure _) Xᶜ = 0)
    (heq : ∀ q : MvPolynomial (Fin n) ℚ,
      ∫ x, χ x * evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x ∂(σ₁ : Measure _) =
        ∫ x, χ x * evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x ∂(σ₂ : Measure _)) :
    σ₁ = σ₂ := by
  refine FiniteMeasure.ext_of_forall_integral_eq fun g ↦ ?_
  have hdiff0 : |∫ x, g x ∂(σ₁ : Measure _) - ∫ x, g x ∂(σ₂ : Measure _)| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    rw [zero_add]
    obtain ⟨q, hq⟩ := exists_rat_poly_cutoff_approx hX hχ_one g (half_pos hε)
    let u : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ χ x * evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x
    have hu_cont : Continuous u :=
      hχ_cd.continuous.mul (contDiff_evalStatePoly _).continuous
    have hu_supp : HasCompactSupport u := hχ_supp.mul_right
    have hu_int1 : Integrable u (σ₁ : Measure _) :=
      hu_cont.integrable_of_hasCompactSupport hu_supp
    have hu_int2 : Integrable u (σ₂ : Measure _) :=
      hu_cont.integrable_of_hasCompactSupport hu_supp
    have hmem1 : ∀ᵐ x ∂(σ₁ : Measure _), x ∈ X := mem_ae_iff.mpr hs₁
    have hmem2 : ∀ᵐ x ∂(σ₂ : Measure _), x ∈ X := mem_ae_iff.mpr hs₂
    have h1 : |∫ x, g x ∂(σ₁ : Measure _) - ∫ x, u x ∂(σ₁ : Measure _)| ≤ ε / 2 := by
      rw [← integral_sub (g.integrable _) hu_int1]
      have hbd : ∀ᵐ x ∂(σ₁ : Measure _), ‖g x - u x‖ ≤ ε / 2 :=
        hmem1.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact (hq x hx).le
      have hbd1 := norm_integral_le_of_norm_le_const hbd
      have hm1' : (σ₁ : Measure (EuclideanSpace ℝ (Fin n))).real Set.univ = (σ₁.mass : ℝ) := by
        rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
      have hm_le : (σ₁.mass : ℝ) ≤ 1 := by exact_mod_cast hm₁
      rw [Real.norm_eq_abs, hm1'] at hbd1
      exact hbd1.trans ((mul_le_mul_of_nonneg_left hm_le (half_pos hε).le).trans_eq (mul_one _))
    have h2 : |∫ x, u x ∂(σ₂ : Measure _) - ∫ x, g x ∂(σ₂ : Measure _)| ≤ ε / 2 := by
      rw [← integral_sub hu_int2 (g.integrable _)]
      have hbd : ∀ᵐ x ∂(σ₂ : Measure _), ‖u x - g x‖ ≤ ε / 2 :=
        hmem2.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact (hq x hx).le
      have hbd2 := norm_integral_le_of_norm_le_const hbd
      have hm2' : (σ₂ : Measure (EuclideanSpace ℝ (Fin n))).real Set.univ = (σ₂.mass : ℝ) := by
        rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
      have hm_le : (σ₂.mass : ℝ) ≤ 1 := by exact_mod_cast hm₂
      rw [Real.norm_eq_abs, hm2'] at hbd2
      exact hbd2.trans ((mul_le_mul_of_nonneg_left hm_le (half_pos hε).le).trans_eq (mul_one _))
    have htri : |∫ x, g x ∂(σ₁ : Measure _) - ∫ x, g x ∂(σ₂ : Measure _)| ≤
        |∫ x, g x ∂(σ₁ : Measure _) - ∫ x, u x ∂(σ₁ : Measure _)| +
          |∫ x, u x ∂(σ₂ : Measure _) - ∫ x, g x ∂(σ₂ : Measure _)| := by
      rw [← heq q]
      exact abs_sub_le _ _ _
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hdiff0)

end TestSeparation

section ContinuousRepresentative

variable {n : ℕ}

private instance instCountableMvPolynomialRat (n : ℕ) :
    Countable (MvPolynomial (Fin n) ℚ) := by
  refine Function.Injective.countable (β := (Fin n →₀ ℕ) →₀ ℚ)
    (f := fun p ↦ Finsupp.onFinset p.support p.coeff
      fun _ h ↦ MvPolynomial.mem_support_iff.mpr h) ?_
  intro p q hpq
  ext m
  simpa using DFunLike.congr_fun hpq m

private lemma nhdsWithin_neBot_of_ae_mem_Ioo {T : ℝ} (hT : 0 < T) {S : Set ℝ}
    (hS : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∈ S) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    (𝓝[S] t₀).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hIoo_sub : Ioo 0 T ⊆ closure (S ∩ Ioo 0 T) := by
    intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min ε (min a (T - a))
    have hδ : 0 < δ := lt_min hε (lt_min ha.1 (sub_pos.mpr ha.2))
    have hball_sub : Ioo (a - δ) (a + δ) ⊆ Ioo 0 T := fun s hs ↦ by
      have h1 : δ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ ≤ T - a := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hnull : (volume.restrict (Ioo 0 T)) Sᶜ = 0 := ae_iff.mp hS
    by_contra! hdisj
    have hsub_compl : Ioo (a - δ) (a + δ) ⊆ Sᶜ ∩ Ioo 0 T := fun s hs ↦ by
      refine ⟨fun hsS ↦ (hdisj s ⟨hsS, hball_sub hs⟩).not_gt ?_, hball_sub hs⟩
      rw [Real.dist_eq, abs_lt]
      have h1 : δ ≤ ε := min_le_left _ _
      constructor <;> linarith [hs.1, hs.2]
    have hpos : 0 < volume (Ioo (a - δ) (a + δ)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hzero : volume (Ioo (a - δ) (a + δ)) = 0 := by
      refine le_antisymm ?_ bot_le
      calc volume (Ioo (a - δ) (a + δ))
          ≤ volume (Sᶜ ∩ Ioo 0 T) := measure_mono hsub_compl
        _ = (volume.restrict (Ioo 0 T)) Sᶜ :=
            (Measure.restrict_apply' measurableSet_Ioo).symm
        _ = 0 := hnull
    exact hpos.ne' hzero
  have hcl : Icc 0 T ⊆ closure (Ioo 0 T) := (closure_Ioo hT.ne).ge
  exact (hcl ht₀ |> closure_minimal hIoo_sub isClosed_closure) |>
    closure_mono inter_subset_left |> fun h ↦ h

private lemma lieDerivative_continuous_on_spaceTime {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lieDerivative f v p.1 p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lieDerivative f v p.1 p.2) =
      fun p ↦ fderiv ℝ v p (1, f p.1 p.2) := funext fun p ↦
    lieDerivative_eq_fderiv ((hv.differentiable one_ne_zero).differentiableAt)
  rw [heq]
  exact (hv.continuous_fderiv one_ne_zero).clm_apply (continuous_const.prodMk hf.continuous)

private lemma exists_continuous_liouville_disintegration
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hX : IsCompact X) (hXsub : X₀ ⊆ X)
    {lam nu : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hlam : lam ∈ probMeasuresOn X₀) (hnu : nu ∈ probMeasuresOn X)
    {mu : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hmu : mu ∈ massMeasuresOn T (Icc 0 T ×ˢ X))
    (hid : IsRelaxedMeasuresIdentity f T lam mu nu) :
    ∃ (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L_lip : ℝ≥0)
      (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (μ_t : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      Continuous (Function.uncurry v) ∧ (∀ t, LipschitzWith L_lip (v t)) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ X, v t x = f t x) ∧
      (∀ s x, Φ s s x = x) ∧
      (∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ) ∧
      (∀ {Y₀ : Set (EuclideanSpace ℝ (Fin n))}, IsUniqueForwardODE f →
        (∀ x₀ ∈ Y₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X) →
        ∀ x₀ ∈ Y₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t = Φ 0 t x₀) ∧
      (∀ t ∈ Icc 0 T, μ_t t ∈ probMeasuresOn X) ∧
      ContinuousOn (fun t ↦ (μ_t t).toFiniteMeasure) (Icc 0 T) ∧
      Measurable (fun t ↦ (μ_t t : Measure (EuclideanSpace ℝ (Fin n)))) ∧
      TauCeti.IsContinuityEquation (fun t ↦ (μ_t t : Measure _)) v 0 T ∧
      TauCeti.IsContinuityEquation (fun t ↦ (μ_t t : Measure _)) f 0 T ∧
      (∀ B : Set (ℝ × EuclideanSpace ℝ (Fin n)), MeasurableSet B →
        (mu : Measure _) B = ∫⁻ t in Icc 0 T, (μ_t t : Measure _) {x | (t, x) ∈ B}) ∧
      μ_t 0 = lam ∧ μ_t T = nu := by
  obtain ⟨v, L_lip, M, Φ, χ, hχ_cd, _, hχ_supp, hχ_one, hv_cont, hv_lip, hM, hv_bd, hv_eq,
    hΦ_id, hΦ_deriv, _, hagree⟩ := exists_cutoff_velocity_and_flow hX hT.le hf
  let muM : Measure (ℝ × EuclideanSpace ℝ (Fin n)) := mu
  have hm_fst : muM.map Prod.fst = volume.restrict (Icc 0 T) :=
    timeMarginal_eq_volume_restrict_Icc hT.le hmu hid
  obtain ⟨N, κ, hκ⟩ := exists_isFiberwiseDisintegration measurable_fst muM
  let μ₀_t : ℝ → Measure (EuclideanSpace ℝ (Fin n)) := fun t ↦ (κ t).map Prod.snd
  have hμ₀_meas : Measurable μ₀_t :=
    (Measure.measurable_map Prod.snd measurable_snd).comp κ.measurable
  have hμ₀_le1 : ∀ t, μ₀_t t Set.univ ≤ 1 := fun t ↦ by
    rw [show μ₀_t t = (κ t).map Prod.snd from rfl, Measure.map_apply measurable_snd .univ,
      preimage_univ]
    exact hκ.measure_univ_le_one t
  have hμ₀_fin : ∀ t, IsFiniteMeasure (μ₀_t t) := fun t ↦
    ⟨(hμ₀_le1 t).trans_lt (by norm_num)⟩
  let μ₀_fin : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin n)) := fun t ↦ ⟨μ₀_t t, hμ₀_fin t⟩
  have hN_null : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∉ N := by
    have h1 : (volume.restrict (Icc 0 T)) N = 0 := by
      rw [← hm_fst]
      exact hκ.map_null
    have h2 : (volume.restrict (Ioo 0 T)) N = 0 :=
      le_antisymm (le_trans (Measure.restrict_mono Ioo_subset_Icc_self le_rfl N) h1.le) bot_le
    exact measure_eq_zero_iff_ae_notMem.mp h2
  have hμ₀_prob : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsProbabilityMeasure (μ₀_t t) :=
    hN_null.mono fun t ht ↦ by
      have : IsProbabilityMeasure (κ t) := hκ.isProbabilityMeasure_of_notMem ht
      exact ⟨by rw [Measure.map_apply measurable_snd .univ, preimage_univ]; exact measure_univ⟩
  have hsupp_mu : muM (Icc 0 T ×ˢ X)ᶜ = 0 := (mem_massMeasuresOn_iff.mp hmu).2
  have hμ₀_supp : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), μ₀_t t Xᶜ = 0 := by
    have hlin : ∫⁻ t, κ t (Icc 0 T ×ˢ X)ᶜ ∂(volume.restrict (Icc 0 T)) = 0 := by
      rw [← hm_fst, hκ.lintegral_apply_eq (measurableSet_Icc.prod hX.measurableSet).compl,
        hsupp_mu]
    have hae_cc : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), κ t (Icc 0 T ×ˢ X)ᶜ = 0 :=
      (lintegral_eq_zero_iff (κ.measurable_coe
        (measurableSet_Icc.prod hX.measurableSet).compl)).mp hlin
    have hae_oo : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), κ t (Icc 0 T ×ˢ X)ᶜ = 0 :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_cc
    filter_upwards [hae_oo] with t ht
    rw [show μ₀_t t = (κ t).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hX.measurableSet.compl]
    exact measure_mono_null (t := (Icc 0 T ×ˢ X)ᶜ) (fun p hp hmem ↦ hp hmem.2) ht
  have hdisint_cont : ∀ {F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, Continuous F →
      ∫ p, F p ∂muM = ∫ t in (0 : ℝ)..T, ∫ x, F (t, x) ∂(μ₀_t t) := by
    intro F hF
    obtain ⟨CF, hCF⟩ := (isCompact_Icc.prod hX).exists_bound_of_continuousOn hF.continuousOn
    have hmem_supp : ∀ᵐ p ∂muM, p ∈ Icc 0 T ×ˢ X := mem_ae_iff.mpr hsupp_mu
    have hF_bd : ∀ᵐ p ∂muM, ‖F p‖ ≤ CF :=
      hmem_supp.mono fun p hp ↦ hCF p hp
    have hF_int : Integrable F muM :=
      (integrable_const CF).mono' hF.aestronglyMeasurable hF_bd
    rw [hκ.integral_eq hF_int, hm_fst, intervalIntegral.integral_of_le hT.le,
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hN_icc : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∉ N := by
      have h1 : (volume.restrict (Icc 0 T)) N = 0 := hm_fst ▸ hκ.map_null
      exact measure_eq_zero_iff_ae_notMem.mp h1
    filter_upwards [ae_imp_of_ae_restrict hN_icc] with t ht hmem
    have htN : t ∉ N := ht hmem
    have : IsFiniteMeasure (κ t) := hκ.isFiniteMeasure t
    have hfib_mem : ∀ᵐ p ∂(κ t), p ∈ Prod.fst ⁻¹' {t} :=
      mem_ae_iff.mpr (hκ.fiber_compl_null_of_notMem htN)
    have hfib : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ F p) =ᵐ[κ t]
        fun p ↦ F (t, p.2) :=
      hfib_mem.mono fun p hp ↦ by
        have hp1 : p.1 = t := by simpa using hp
        dsimp only
        rw [show p = (t, p.2) from Prod.ext hp1 rfl]
    rw [integral_congr_ae hfib, show μ₀_t t = (κ t).map Prod.snd from rfl]
    have hFt_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ F (t, x) :=
      hF.comp (continuous_const.prodMk continuous_id)
    exact (integral_map measurable_snd.aemeasurable hFt_cont.aestronglyMeasurable).symm
  have hce₀_v : TauCeti.IsContinuityEquation μ₀_t v 0 T := by
    have hmass_top : ∫⁻ t in Ioo 0 T, μ₀_t t Set.univ < (⊤ : ℝ≥0∞) :=
      calc ∫⁻ t in Ioo 0 T, μ₀_t t Set.univ
          ≤ ∫⁻ _ in Ioo 0 T, (1 : ℝ≥0∞) := setLIntegral_mono_ae' measurableSet_Ioo
            (Eventually.of_forall fun t _ ↦ hμ₀_le1 t)
        _ = volume (Ioo 0 T) := by simp
        _ < (⊤ : ℝ≥0∞) := measure_Ioo_lt_top
    have hen_top : ∫⁻ t in Ioo 0 T, ∫⁻ x, ‖v t x‖ₑ ∂(μ₀_t t) < (⊤ : ℝ≥0∞) := by
      have hbd : ∀ t, ∫⁻ x, ‖v t x‖ₑ ∂(μ₀_t t) ≤ ENNReal.ofReal M := fun t ↦ by
        have hae : ∀ᵐ x ∂(μ₀_t t), ‖v t x‖ₑ ≤ ENNReal.ofReal M := ae_of_all _ fun x ↦ by
          rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hM, ENNReal.coe_le_coe,
            ← NNReal.coe_le_coe]
          exact hv_bd t x
        calc ∫⁻ x, ‖v t x‖ₑ ∂(μ₀_t t)
            ≤ ∫⁻ _, ENNReal.ofReal M ∂(μ₀_t t) := lintegral_mono_ae hae
          _ = ENNReal.ofReal M * μ₀_t t Set.univ := lintegral_const _
          _ ≤ ENNReal.ofReal M * 1 := by gcongr; exact hμ₀_le1 t
          _ = ENNReal.ofReal M := mul_one _
      calc ∫⁻ t in Ioo 0 T, ∫⁻ x, ‖v t x‖ₑ ∂(μ₀_t t)
          ≤ ∫⁻ _ in Ioo 0 T, ENNReal.ofReal M := setLIntegral_mono_ae' measurableSet_Ioo
            (Eventually.of_forall fun t _ ↦ hbd t)
        _ = ENNReal.ofReal M * volume (Ioo 0 T) := setLIntegral_const _ _
        _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
    refine ⟨hμ₀_meas, hv_cont.measurable, hmass_top, hen_top, fun φ hφ hφc hφs ↦ ?_⟩
    have hφ0 : ∀ x, φ (0, x) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφs hmem).1.1.false
    have hφT : ∀ x, φ (T, x) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφs hmem).1.2.false
    have hφ_cd1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hid_φ := hid φ hφ_cd1
    simp_rw [hφT, hφ0, integral_zero, sub_zero] at hid_φ
    have hL_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        lieDerivative f φ p.1 p.2) :=
      lieDerivative_continuous_on_spaceTime hf hφ_cd1
    have hdis := hdisint_cont hL_cont
    have hdis' : ∫ t in (0 : ℝ)..T, ∫ x, lieDerivative f φ t x ∂(μ₀_t t) = 0 := by
      simpa [muM] using hdis.symm.trans hid_φ
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hdis'
    refine Eq.trans ?_ hdis'
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ae_imp_of_ae_restrict hμ₀_supp] with t htsupp ht
    have hmemX : ∀ᵐ x ∂(μ₀_t t), x ∈ X := mem_ae_iff.mpr (htsupp ht)
    refine integral_congr_ae (hmemX.mono fun x hx ↦ ?_)
    dsimp only
    rw [hv_eq t (Ioo_subset_Icc_self ht) x hx]
    exact (lieDerivative_eq_fderiv ((hφ_cd1.differentiable one_ne_zero).differentiableAt)).symm
  let u_q_x : MvPolynomial (Fin n) ℚ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q x ↦ χ x * evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x
  let u_q : MvPolynomial (Fin n) ℚ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q p ↦ u_q_x q p.2
  have hu_cd : ∀ q, ContDiff ℝ 1 (u_q q) := fun q ↦ by
    have hx : ContDiff ℝ 1 (u_q_x q) :=
      (hχ_cd.of_le (by simp)).mul ((contDiff_evalStatePoly _).of_le (by simp))
    exact hx.comp contDiff_snd
  have hu_bdd : ∀ q, ∃ Mq Mq' : ℝ,
      (∀ p, ‖u_q q p‖ ≤ Mq) ∧ (∀ p, ‖fderiv ℝ (u_q q) p‖ ≤ Mq') := fun q ↦ by
    have hx_cont : Continuous (u_q_x q) :=
      hχ_cd.continuous.mul (contDiff_evalStatePoly _).continuous
    have hx_supp : HasCompactSupport (u_q_x q) := hχ_supp.mul_right
    obtain ⟨Mq0, hMq0⟩ := hx_cont.bounded_above_of_compact_support hx_supp
    have hdx_cont : Continuous (fderiv ℝ (u_q_x q)) :=
      ((hχ_cd.of_le (by simp)).mul ((contDiff_evalStatePoly _).of_le (by simp))).continuous_fderiv
        one_ne_zero
    have hdx_supp : HasCompactSupport (fderiv ℝ (u_q_x q)) := hx_supp.fderiv ℝ
    obtain ⟨Mq0', hMq0'⟩ := hdx_cont.bounded_above_of_compact_support hdx_supp
    refine ⟨max Mq0 0, max Mq0' 0, fun p ↦ (hMq0 p.2).trans (le_max_left _ _), fun p ↦ ?_⟩
    have hu_diff : DifferentiableAt ℝ (u_q_x q) p.2 :=
      (((hχ_cd.of_le (by simp)).mul
        ((contDiff_evalStatePoly _).of_le (by simp))).differentiable one_ne_zero).differentiableAt
    have hfd : fderiv ℝ (u_q q) p =
        (fderiv ℝ (u_q_x q) p.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))) :=
      (hu_diff.hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt).fderiv
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
        change ‖p.2‖ ≤ 1 * ‖p‖
        rw [Prod.norm_def, one_mul]
        exact le_max_right _ _
    rw [hfd]
    calc ‖(fderiv ℝ (u_q_x q) p.2).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖
        ≤ ‖fderiv ℝ (u_q_x q) p.2‖ *
            ‖ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (u_q_x q) p.2‖ * 1 :=
          mul_le_mul_of_nonneg_left hsnd (norm_nonneg _)
      _ = ‖fderiv ℝ (u_q_x q) p.2‖ := mul_one _
      _ ≤ max Mq0' 0 := (hMq0' p.2).trans (le_max_left _ _)
  have hw_ex : ∀ q : MvPolynomial (Fin n) ℚ,
      ∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 T) ∧
        (fun t ↦ ∫ x, u_q_x q x ∂(μ₀_t t)) =ᵐ[volume.restrict (Ioo 0 T)] w := fun q ↦ by
    obtain ⟨Mq, Mq', hMq, hMq'⟩ := hu_bdd q
    exact (hce₀_v.hasWeakLineDerivOn_integral (hu_cd q) hMq hMq').exists_continuousOn_ae_eq
      (hce₀_v.integrableOn_integral_fderiv_of_norm_fderiv_le hMq')
  choose w hw_cont hw_ae using hw_ex
  have hw_ae_all : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ q : MvPolynomial (Fin n) ℚ, ∫ x, u_q_x q x ∂(μ₀_t t) = w q t :=
    ae_all_iff.mpr hw_ae
  let G_t : Set ℝ :=
    {t ∈ Ioo 0 T | IsProbabilityMeasure (μ₀_t t) ∧ μ₀_t t Xᶜ = 0 ∧
      ∀ q : MvPolynomial (Fin n) ℚ, ∫ x, u_q_x q x ∂(μ₀_t t) = w q t}
  have hG_t : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∈ G_t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hμ₀_prob, hμ₀_supp, hw_ae_all]
      with t ht1 ht2 ht3 ht4
    exact ⟨ht1, ht2, ht3, ht4⟩
  have hG_sub : G_t ⊆ Icc 0 T := fun _ ht ↦ Ioo_subset_Icc_self ht.1
  let K_meas : Set (FiniteMeasure (EuclideanSpace ℝ (Fin n))) :=
    {σ | σ.mass ≤ 1 ∧ σ Xᶜ = 0}
  have hK_meas : IsCompact K_meas := isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 hX
  let u_bcf : MvPolynomial (Fin n) ℚ → (EuclideanSpace ℝ (Fin n) →ᵇ ℝ) := fun q ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (u_q_x q)
      (hχ_cd.continuous.mul (contDiff_evalStatePoly _).continuous)
      (Classical.choose (hu_bdd q))
      fun x ↦ (Classical.choose_spec (Classical.choose_spec (hu_bdd q))).1 (0, x)
  have hu_bcf_apply : ∀ q x, u_bcf q x = u_q_x q x := fun q x ↦ rfl
  have hcl_char : ∀ {t : ℝ} (ht : t ∈ Icc 0 T) {σ : FiniteMeasure (EuclideanSpace ℝ (Fin n))}
      {l : Filter ℝ} [l.NeBot] {φ : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin n))}
      (hl_lim : ∀ q, Tendsto (fun s ↦ ∫ x, u_q_x q x ∂(φ s : Measure _)) l (𝓝 (w q t)))
      (hm_lim : Tendsto (fun s ↦ ((φ s).mass : ℝ)) l (𝓝 (1 : ℝ)))
      (hcp : MapClusterPt σ l φ),
      σ.mass = 1 ∧ ∀ q, ∫ x, u_q_x q x ∂(σ : Measure _) = w q t := by
    intro t _ σ l _ φ hl_lim hm_lim hcp
    refine ⟨?_, fun q ↦ ?_⟩
    · have hint_one : ∀ ξ : FiniteMeasure (EuclideanSpace ℝ (Fin n)),
          ∫ x : EuclideanSpace ℝ (Fin n), (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) x
            ∂(ξ : Measure (EuclideanSpace ℝ (Fin n))) = (ξ.mass : ℝ) := fun ξ ↦ by
        change ∫ _ : EuclideanSpace ℝ (Fin n), (1 : ℝ)
            ∂(ξ : Measure (EuclideanSpace ℝ (Fin n))) = (ξ.mass : ℝ)
        rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, ← FiniteMeasure.ennreal_mass,
          ENNReal.coe_toReal]
      have hcont_m : Continuous fun ξ : FiniteMeasure (EuclideanSpace ℝ (Fin n)) ↦
          ∫ x, (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) x ∂(ξ : Measure _) :=
        FiniteMeasure.continuous_integral_boundedContinuousFunction 1
      have hcp_m : ClusterPt (∫ x, (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) x ∂(σ : Measure _))
          (Filter.map (fun s ↦ ∫ x, (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) x ∂(φ s : Measure _))
            l) := by
        simpa only [Filter.map_map, Function.comp_def] using
          hcp.map hcont_m.continuousAt tendsto_map
      simp_rw [hint_one] at hcp_m
      have hm_eq : (σ.mass : ℝ) = 1 :=
        eq_of_nhds_neBot (hcp_m.neBot.mono (inf_le_inf_left _ hm_lim))
      exact NNReal.coe_injective hm_eq
    · have hcont_q : Continuous fun ξ : FiniteMeasure (EuclideanSpace ℝ (Fin n)) ↦
          ∫ x, u_bcf q x ∂(ξ : Measure _) :=
        FiniteMeasure.continuous_integral_boundedContinuousFunction (u_bcf q)
      have hcp_q : ClusterPt (∫ x, u_bcf q x ∂(σ : Measure _))
          (Filter.map (fun s ↦ ∫ x, u_bcf q x ∂(φ s : Measure _)) l) := by
        simpa only [Filter.map_map, Function.comp_def] using
          hcp.map hcont_q.continuousAt tendsto_map
      simp_rw [hu_bcf_apply] at hcp_q
      exact eq_of_nhds_neBot (hcp_q.neBot.mono (inf_le_inf_left _ (hl_lim q)))
  have hν_ex : ∀ t : ↥(Icc 0 T), ∃ σ : FiniteMeasure (EuclideanSpace ℝ (Fin n)),
      σ ∈ K_meas ∧ MapClusterPt σ (𝓝[G_t] (t : ℝ)) μ₀_fin ∧
      σ.mass = 1 ∧ ∀ q, ∫ x, u_q_x q x ∂(σ : Measure _) = w q t := fun t ↦ by
    have : (𝓝[G_t] (t : ℝ)).NeBot := nhdsWithin_neBot_of_ae_mem_Ioo hT hG_t t.2
    have hmem_K : ∀ᶠ s in 𝓝[G_t] (t : ℝ), μ₀_fin s ∈ K_meas :=
      eventually_mem_nhdsWithin.mono fun s hs ↦ by
        refine ⟨?_, (FiniteMeasure.null_iff_toMeasure_null (μ₀_fin s) Xᶜ).mpr hs.2.2.1⟩
        have : IsProbabilityMeasure (μ₀_t s) := hs.2.1
        have hm_eq : ((μ₀_fin s).mass : ℝ≥0∞) = 1 := by
          rw [FiniteMeasure.ennreal_mass]
          change μ₀_t s Set.univ = 1
          exact measure_univ
        exact (ENNReal.coe_inj.mp hm_eq).le
    obtain ⟨σ, hσK, hσcp⟩ := hK_meas.exists_clusterPt (tendsto_principal.mpr hmem_K)
    have hl_lim : ∀ q, Tendsto (fun s ↦ ∫ x, u_q_x q x ∂(μ₀_fin s : Measure _))
        (𝓝[G_t] (t : ℝ)) (𝓝 (w q t)) := fun q ↦ by
      have htend : Tendsto (w q) (𝓝[G_t] (t : ℝ)) (𝓝 (w q t)) :=
        (hw_cont q t t.2).mono_left (nhdsWithin_mono (t : ℝ) hG_sub)
      refine htend.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      exact (hs.2.2.2 q).symm
    have hm_lim : Tendsto (fun s ↦ ((μ₀_fin s).mass : ℝ)) (𝓝[G_t] (t : ℝ)) (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      have : IsProbabilityMeasure (μ₀_t s) := hs.2.1
      have hm_eq : ((μ₀_fin s).mass : ℝ≥0∞) = 1 := by
        rw [FiniteMeasure.ennreal_mass]
        change μ₀_t s Set.univ = 1
        exact measure_univ
      exact (congrArg NNReal.toReal (ENNReal.coe_inj.mp hm_eq)).symm
    obtain ⟨hσm, hσw⟩ := hcl_char t.2 hl_lim hm_lim hσcp
    exact ⟨σ, hσK, hσcp, hσm, hσw⟩
  let ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin n)) := fun t ↦
    Classical.choose (hν_ex (projIcc 0 T hT.le t))
  have hν_spec : ∀ t ∈ Icc 0 T, ν t ∈ K_meas ∧ (ν t).mass = 1 ∧
      ∀ q, ∫ x, u_q_x q x ∂(ν t : Measure _) = w q t := fun t ht ↦ by
    have h := Classical.choose_spec (hν_ex ⟨t, ht⟩)
    have hp : projIcc 0 T hT.le t = ⟨t, ht⟩ := projIcc_of_mem hT.le ht
    simpa only [ν, hp] using ⟨h.1, h.2.2.1, h.2.2.2⟩
  have hν_cont : ContinuousOn ν (Icc 0 T) := fun t ht ↦ by
    refine hK_meas.tendsto_nhds_of_unique_mapClusterPt
      (eventually_mem_nhdsWithin.mono fun s hs ↦ (hν_spec s hs).1) fun σ hσK hσcp ↦ ?_
    have hl_lim : ∀ q, Tendsto (fun s ↦ ∫ x, u_q_x q x ∂(ν s : Measure _))
        (𝓝[Icc 0 T] t) (𝓝 (w q t)) := fun q ↦
      (hw_cont q t ht).congr' (eventually_mem_nhdsWithin.mono fun s hs ↦
        ((hν_spec s hs).2.2 q).symm)
    have hm_lim : Tendsto (fun s ↦ ((ν s).mass : ℝ)) (𝓝[Icc 0 T] t) (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ by
        dsimp only
        rw [(hν_spec s hs).2.1, NNReal.coe_one])
    have : (𝓝[Icc 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure ht)
    obtain ⟨hσm, hσw⟩ := hcl_char ht hl_lim hm_lim hσcp
    exact finMeasure_eq_of_forall_rat_poly_integral_eq hX hχ_cd hχ_supp hχ_one
      hσm.le ((FiniteMeasure.null_iff_toMeasure_null σ Xᶜ).mp hσK.2)
      (hν_spec t ht).2.1.le
      ((FiniteMeasure.null_iff_toMeasure_null (ν t) Xᶜ).mp (hν_spec t ht).1.2)
      fun q ↦ (hσw q).trans ((hν_spec t ht).2.2 q).symm
  have hν_prob : ∀ t, IsProbabilityMeasure (ν t : Measure (EuclideanSpace ℝ (Fin n))) := fun t ↦ by
    have hmass : (ν t).mass = 1 :=
      (Classical.choose_spec (hν_ex (projIcc 0 T hT.le t))).2.2.1
    exact ⟨by rw [← FiniteMeasure.ennreal_mass, hmass, ENNReal.coe_one]⟩
  let μ_t : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := fun t ↦
    ⟨(ν t : Measure _), hν_prob t⟩
  have hμ_toFin : ∀ t, (μ_t t).toFiniteMeasure = ν t := fun t ↦ by
    ext s
    rfl
  have hμ_cont : ContinuousOn (fun t ↦ (μ_t t).toFiniteMeasure) (Icc 0 T) := by
    simpa [hμ_toFin] using hν_cont
  have hμ_cont_all : Continuous ν := by
    have hproj : Continuous (fun t ↦ (projIcc 0 T hT.le t : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc (h := hT.le))
    have hcomp : ContinuousOn (fun t ↦ ν (projIcc 0 T hT.le t : ℝ)) Set.univ :=
      hν_cont.comp hproj.continuousOn fun t _ ↦ (projIcc 0 T hT.le t).2
    rw [continuousOn_univ] at hcomp
    refine hcomp.congr fun t ↦ ?_
    simp [ν]
  have hμ_meas : Measurable (fun t ↦ (μ_t t : Measure (EuclideanSpace ℝ (Fin n)))) := by
    refine measurable_measure_of_measurable_integral_boundedContinuousFunction fun g ↦ ?_
    have hcont_g : Continuous fun t ↦ ∫ x, g x ∂(μ_t t : Measure _) :=
      (FiniteMeasure.continuous_integral_boundedContinuousFunction g).comp hμ_cont_all
    exact hcont_g.measurable
  have hμ_ae : (fun t ↦ (μ_t t : Measure _)) =ᵐ[volume.restrict (Ioo 0 T)] μ₀_t := by
    filter_upwards [hG_t] with t ht
    have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht.1
    have heq : (μ_t t).toFiniteMeasure = μ₀_fin t := by
      rw [hμ_toFin]
      have hprob0 : IsProbabilityMeasure (μ₀_t t) := ht.2.1
      have hm0 : (μ₀_fin t).mass = 1 := by
        have hm_eq : ((μ₀_fin t).mass : ℝ≥0∞) = 1 := by
          rw [FiniteMeasure.ennreal_mass]
          change μ₀_t t Set.univ = 1
          exact measure_univ
        exact ENNReal.coe_inj.mp hm_eq
      exact finMeasure_eq_of_forall_rat_poly_integral_eq hX hχ_cd hχ_supp hχ_one
        (hν_spec t ht_icc).2.1.le
        ((FiniteMeasure.null_iff_toMeasure_null (ν t) Xᶜ).mp (hν_spec t ht_icc).1.2)
        hm0.le ht.2.2.1 fun q ↦ ((hν_spec t ht_icc).2.2 q).trans (ht.2.2.2 q).symm
    exact congrArg FiniteMeasure.toMeasure heq
  have hμ_ce_v : TauCeti.IsContinuityEquation (fun t ↦ (μ_t t : Measure _)) v 0 T := by
    have hmass_top : ∫⁻ t in Ioo 0 T,
        (μ_t t : Measure (EuclideanSpace ℝ (Fin n))) Set.univ < (⊤ : ℝ≥0∞) := by
      have hle : ∀ t ∈ Ioo 0 T,
          (μ_t t : Measure (EuclideanSpace ℝ (Fin n))) Set.univ = 1 := fun _ _ ↦ measure_univ
      rw [setLIntegral_congr_fun measurableSet_Ioo hle, setLIntegral_const, one_mul]
      exact measure_Ioo_lt_top
    have hen_top : ∫⁻ t in Ioo 0 T,
        ∫⁻ x, ‖v t x‖ₑ ∂(μ_t t : Measure (EuclideanSpace ℝ (Fin n))) < (⊤ : ℝ≥0∞) := by
      have hcongr : (fun t ↦ ∫⁻ x, ‖v t x‖ₑ ∂(μ_t t : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[
          volume.restrict (Ioo 0 T)]
          fun t ↦ ∫⁻ x, ‖v t x‖ₑ ∂(μ₀_t t) := hμ_ae.mono fun t ht ↦ by
        dsimp only at ht ⊢
        rw [ht]
      rw [setLIntegral_congr_fun_ae measurableSet_Ioo (ae_imp_of_ae_restrict hcongr)]
      exact hce₀_v.lintegral_lintegral_enorm_lt_top
    refine ⟨hμ_meas, hv_cont.measurable, hmass_top, hen_top, fun φ hφ hφc hφs ↦ ?_⟩
    have hcongr : (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x)
        ∂(μ_t t : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[
        volume.restrict (Ioo 0 T)]
        fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ₀_t t) :=
      hμ_ae.mono fun t ht ↦ by
        dsimp only at ht ⊢
        rw [ht]
    rw [setIntegral_congr_ae measurableSet_Ioo (ae_imp_of_ae_restrict hcongr)]
    exact hce₀_v.integral_integral_fderiv_eq_zero hφ hφc hφs
  have hμ_ce_f : TauCeti.IsContinuityEquation (fun t ↦ (μ_t t : Measure _)) f 0 T := by
    have hcongr_v : ∀ᵐ t, t ∈ Ioo 0 T → (v t) =ᵐ[(μ_t t : Measure _)] (f t) := by
      filter_upwards with t ht
      have hsupp : (μ_t t : Measure _) Xᶜ = 0 :=
        (FiniteMeasure.null_iff_toMeasure_null (ν t) Xᶜ).mp
          (hν_spec t (Ioo_subset_Icc_self ht)).1.2
      have hmemX : ∀ᵐ x ∂(μ_t t : Measure _), x ∈ X := mem_ae_iff.mpr hsupp
      exact hmemX.mono fun x hx ↦ hv_eq t (Ioo_subset_Icc_self ht) x hx
    exact hμ_ce_v.congr hf.continuous.measurable hcongr_v
  have hrec : ∀ B : Set (ℝ × EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      (mu : Measure _) B = ∫⁻ t in Icc 0 T, (μ_t t : Measure _) {x | (t, x) ∈ B} := by
    intro B hB
    rw [← hκ.lintegral_apply_eq hB, hm_fst]
    have hN_icc : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∉ N := by
      have h1 : (volume.restrict (Icc 0 T)) N = 0 := hm_fst ▸ hκ.map_null
      exact measure_eq_zero_iff_ae_notMem.mp h1
    have hμ_ae_icc : (fun t ↦ (μ_t t : Measure _)) =ᵐ[volume.restrict (Icc 0 T)] μ₀_t := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hμ_ae
    refine setLIntegral_congr_fun_ae measurableSet_Icc ?_
    filter_upwards [ae_imp_of_ae_restrict hN_icc, ae_imp_of_ae_restrict hμ_ae_icc]
      with t htN hteq ht_mem
    have htN' : t ∉ N := htN ht_mem
    have hteq' : (μ_t t : Measure _) = μ₀_t t := hteq ht_mem
    have hB_t : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | (t, x) ∈ B} :=
      measurable_prodMk_left hB
    rw [hteq', show μ₀_t t = (κ t).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hB_t]
    have hfib_null := hκ.fiber_compl_null_of_notMem htN'
    have hsub1 : B \ (Prod.snd ⁻¹' {x | (t, x) ∈ B}) ⊆ (Prod.fst ⁻¹' {t})ᶜ := by
      intro p hp hp1
      have hp1' : p.1 = t := by simpa using hp1
      exact hp.2 (by simpa [← hp1'] using hp.1)
    have hsub2 : (Prod.snd ⁻¹' {x | (t, x) ∈ B}) \ B ⊆ (Prod.fst ⁻¹' {t})ᶜ := by
      intro p hp hp1
      have hp1' : p.1 = t := by simpa using hp1
      have hp_eq : (t, p.2) = p := Prod.ext hp1'.symm rfl
      have hmemB : (t, p.2) ∈ B := hp.1
      exact hp.2 (hp_eq ▸ hmemB)
    exact measure_congr (ae_eq_set.mpr ⟨measure_mono_null hsub1 hfib_null,
      measure_mono_null hsub2 hfib_null⟩)
  obtain ⟨ξ, hξ_cd, _, hξ_int, hξ_supp, _⟩ :=
    IsCompact.exists_contDiff_cutoff (isCompact_Icc (a := (0 : ℝ)) (b := T))
      isOpen_univ (subset_univ _)
  have hξ_eq : ∀ t ∈ Icc 0 T, ξ t = 1 := fun t ht ↦ mem_preimage.mp (interior_subset (hξ_int ht))
  have hend_id : ∀ (θ : ℝ → ℝ), ContDiff ℝ 1 θ → HasCompactSupport θ →
      ∀ q : MvPolynomial (Fin n) ℚ,
        θ T * ∫ x, u_q_x q x ∂(nu : Measure _) - θ 0 * ∫ x, u_q_x q x ∂(lam : Measure _) =
          θ T * ∫ x, u_q_x q x ∂(μ_t T : Measure _) -
            θ 0 * ∫ x, u_q_x q x ∂(μ_t 0 : Measure _) := by
    intro θ hθ_cd hθ_supp q
    let wθ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ θ p.1 * u_q_x q p.2
    have hu_x_cd : ContDiff ℝ 1 (u_q_x q) :=
      (hχ_cd.of_le (by simp)).mul ((contDiff_evalStatePoly _).of_le (by simp))
    have hwθ_cd : ContDiff ℝ 1 wθ := (hθ_cd.comp contDiff_fst).mul (hu_x_cd.comp contDiff_snd)
    have hwθ_supp : HasCompactSupport wθ := by
      have hu_supp : HasCompactSupport (u_q_x q) := hχ_supp.mul_right
      refine HasCompactSupport.of_support_subset_isCompact
        (hθ_supp.prod hu_supp) fun p hp ↦ ?_
      rw [Function.mem_support] at hp
      refine ⟨subset_tsupport _ fun h0 ↦ hp (by simp [wθ, h0]),
        subset_tsupport _ fun h0 ↦ hp (by simp [wθ, h0])⟩
    obtain ⟨Mw, hMw⟩ := hwθ_cd.continuous.bounded_above_of_compact_support hwθ_supp
    obtain ⟨Mw', hMw'⟩ := (hwθ_cd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (hwθ_supp.fderiv ℝ)
    have hlhs : ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f wθ p.1 p.2
        ∂(mu : Measure (ℝ × EuclideanSpace ℝ (Fin n))) =
        θ T * ∫ x, u_q_x q x ∂(nu : Measure _) -
          θ 0 * ∫ x, u_q_x q x ∂(lam : Measure _) := by
      have h1 := hid wθ hwθ_cd
      change ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f wθ p.1 p.2
          ∂(mu : Measure (ℝ × EuclideanSpace ℝ (Fin n))) =
          ∫ x, θ T * u_q_x q x ∂(nu : Measure _) -
            ∫ x, θ 0 * u_q_x q x ∂(lam : Measure _) at h1
      simpa only [integral_const_mul] using h1
    have hrhs_dis : ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f wθ p.1 p.2
        ∂(mu : Measure (ℝ × EuclideanSpace ℝ (Fin n))) =
        ∫ r in (0 : ℝ)..T, ∫ x, fderiv ℝ wθ (r, x) (1, v r x) ∂(μ_t r : Measure _) := by
      rw [hdisint_cont (lieDerivative_continuous_on_spaceTime hf hwθ_cd),
        intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
      have hμ_ae_icc : (fun t ↦ (μ_t t : Measure _)) =ᵐ[volume.restrict (Icc 0 T)] μ₀_t := by
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hμ_ae
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [ae_imp_of_ae_restrict hμ_ae_icc] with r hr hricc
      rw [← hr hricc]
      have hsupp : (μ_t r : Measure _) Xᶜ = 0 :=
        (FiniteMeasure.null_iff_toMeasure_null (ν r) Xᶜ).mp (hν_spec r hricc).1.2
      have hmemX : ∀ᵐ x ∂(μ_t r : Measure _), x ∈ X := mem_ae_iff.mpr hsupp
      refine integral_congr_ae (hmemX.mono fun x hx ↦ ?_)
      dsimp only
      rw [lieDerivative_eq_fderiv ((hwθ_cd.differentiable one_ne_zero).differentiableAt),
        hv_eq r hricc x hx]
    have hrhs_ep : ∫ r in (0 : ℝ)..T, ∫ x, fderiv ℝ wθ (r, x) (1, v r x) ∂(μ_t r : Measure _) =
        θ T * ∫ x, u_q_x q x ∂(μ_t T : Measure _) -
          θ 0 * ∫ x, u_q_x q x ∂(μ_t 0 : Measure _) := by
      have hftc := hμ_ce_v.intervalIntegral_integral_fderiv_eq_sub
        (ν := fun t ↦ (μ_t t).toFiniteMeasure) hμ_cont hwθ_cd hMw hMw'
        ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
      change ∫ r in (0 : ℝ)..T, ∫ x, fderiv ℝ wθ (r, x) (1, v r x) ∂(μ_t r : Measure _) =
          ∫ x, θ T * u_q_x q x ∂(μ_t T : Measure _) -
            ∫ x, θ 0 * u_q_x q x ∂(μ_t 0 : Measure _) at hftc
      simpa only [integral_const_mul] using hftc
    exact hlhs.symm.trans (hrhs_dis.trans hrhs_ep)
  have hμ0_eq : μ_t 0 = lam := by
    let θ₀ : ℝ → ℝ := fun t ↦ ξ t * (T - t)
    have hθ₀_cd : ContDiff ℝ 1 θ₀ :=
      (hξ_cd.of_le (by simp)).mul (contDiff_const.sub contDiff_id)
    have hθ₀_supp : HasCompactSupport θ₀ := hξ_supp.mul_right
    have heq_q : ∀ q, ∫ x, u_q_x q x ∂(lam : Measure _) = ∫ x, u_q_x q x ∂(μ_t 0 : Measure _) :=
      fun q ↦ by
        have h := hend_id θ₀ hθ₀_cd hθ₀_supp q
        have hT1 : θ₀ T = 0 := by simp [θ₀]
        have h01 : θ₀ 0 = T := by
          simp [θ₀, hξ_eq 0 ⟨le_rfl, hT.le⟩]
        rw [hT1, h01, zero_mul, zero_sub, zero_mul, zero_sub, neg_inj] at h
        exact mul_left_cancel₀ hT.ne' h
    have hlamX : (lam : Measure _) Xᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hXsub) (mem_probMeasuresOn_iff.mp hlam)
    have hlam_mass : lam.toFiniteMeasure.mass ≤ 1 := by
      have hm_eq : ((lam.toFiniteMeasure).mass : ℝ≥0∞) = 1 := by
        rw [FiniteMeasure.ennreal_mass]
        change (lam : Measure (EuclideanSpace ℝ (Fin n))) Set.univ = 1
        exact measure_univ
      exact (ENNReal.coe_inj.mp hm_eq).le
    have hfin : (μ_t 0).toFiniteMeasure = lam.toFiniteMeasure :=
      finMeasure_eq_of_forall_rat_poly_integral_eq hX hχ_cd hχ_supp hχ_one
        (hν_spec 0 ⟨le_rfl, hT.le⟩).2.1.le
        ((FiniteMeasure.null_iff_toMeasure_null (ν 0) Xᶜ).mp
          (hν_spec 0 ⟨le_rfl, hT.le⟩).1.2)
        hlam_mass hlamX fun q ↦ (heq_q q).symm
    exact Subtype.ext (congrArg FiniteMeasure.toMeasure hfin)
  have hμT_eq : μ_t T = nu := by
    let θ₁ : ℝ → ℝ := fun t ↦ ξ t * t
    have hθ₁_cd : ContDiff ℝ 1 θ₁ := (hξ_cd.of_le (by simp)).mul contDiff_id
    have hθ₁_supp : HasCompactSupport θ₁ := hξ_supp.mul_right
    have heq_q : ∀ q, ∫ x, u_q_x q x ∂(nu : Measure _) = ∫ x, u_q_x q x ∂(μ_t T : Measure _) :=
      fun q ↦ by
        have h := hend_id θ₁ hθ₁_cd hθ₁_supp q
        have hT1 : θ₁ T = T := by
          simp [θ₁, hξ_eq T ⟨hT.le, le_rfl⟩]
        have h01 : θ₁ 0 = 0 := by simp [θ₁]
        rw [hT1, h01, zero_mul, sub_zero, zero_mul, sub_zero] at h
        exact mul_left_cancel₀ hT.ne' h
    have hnu_mass : nu.toFiniteMeasure.mass ≤ 1 := by
      have hm_eq : ((nu.toFiniteMeasure).mass : ℝ≥0∞) = 1 := by
        rw [FiniteMeasure.ennreal_mass]
        change (nu : Measure (EuclideanSpace ℝ (Fin n))) Set.univ = 1
        exact measure_univ
      exact (ENNReal.coe_inj.mp hm_eq).le
    have hfin : (μ_t T).toFiniteMeasure = nu.toFiniteMeasure :=
      finMeasure_eq_of_forall_rat_poly_integral_eq hX hχ_cd hχ_supp hχ_one
        (hν_spec T ⟨hT.le, le_rfl⟩).2.1.le
        ((FiniteMeasure.null_iff_toMeasure_null (ν T) Xᶜ).mp
          (hν_spec T ⟨hT.le, le_rfl⟩).1.2)
        hnu_mass (mem_probMeasuresOn_iff.mp hnu) fun q ↦ (heq_q q).symm
    exact Subtype.ext (congrArg FiniteMeasure.toMeasure hfin)
  exact ⟨v, L_lip, Φ, μ_t, hv_cont, hv_lip, hv_eq, hΦ_id, hΦ_deriv, @hagree,
    fun t ht ↦ mem_probMeasuresOn_iff.mpr
      ((FiniteMeasure.null_iff_toMeasure_null (ν t) Xᶜ).mp (hν_spec t ht).1.2),
    hμ_cont, hμ_meas, hμ_ce_v, hμ_ce_f, hrec, hμ0_eq, hμT_eq⟩

end ContinuousRepresentative

section PublicTheorems

variable {n m : ℕ}

/-- **Converse Liouville characterization**:
every triple `(lam, mu, nu)` with `lam ∈ probMeasuresOn X₀`, `nu ∈ probMeasuresOn X`,
`mu ∈ massMeasuresOn T ([0, T] × X)` (`X₀ ⊆ X` compact, `0 ≤ T`, `f ∈ C¹`) satisfying
`IsRelaxedMeasuresIdentity f T lam mu nu` admits a
disintegration `μ(dt, dx) = μ_t(dx) dt` where `μ_t : [0, T] → Prob(X)` is narrowly continuous on
`[0, T]`, solves `TauCeti.IsContinuityEquation` with velocity `f` on `(0, T)`, and satisfies
`μ_t 0 = lam` and `μ_t T = nu`. -/
theorem liouville_characterization
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hX : IsCompact X) (hXsub : X₀ ⊆ X)
    {lam nu : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hlam : lam ∈ probMeasuresOn X₀) (hnu : nu ∈ probMeasuresOn X)
    {mu : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hmu : mu ∈ massMeasuresOn T (Icc 0 T ×ˢ X))
    (hid : IsRelaxedMeasuresIdentity f T lam mu nu) :
    ∃ μ_t : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
      (∀ t ∈ Icc 0 T, μ_t t ∈ probMeasuresOn X) ∧
      ContinuousOn (fun t ↦ (μ_t t).toFiniteMeasure) (Icc 0 T) ∧
      Measurable (fun t ↦ (μ_t t : Measure (EuclideanSpace ℝ (Fin n)))) ∧
      TauCeti.IsContinuityEquation (fun t ↦ (μ_t t : Measure _)) f 0 T ∧
      (∀ B : Set (ℝ × EuclideanSpace ℝ (Fin n)), MeasurableSet B →
        (mu : Measure _) B = ∫⁻ t in Icc 0 T, (μ_t t : Measure _) {x | (t, x) ∈ B}) ∧
      μ_t 0 = lam ∧ μ_t T = nu := by
  rcases hT.eq_or_lt with rfl | hTpos
  · obtain ⟨χ, hχ_cd, _, hχ_int, hχ_supp, _⟩ :=
      IsCompact.exists_contDiff_cutoff hX isOpen_univ (subset_univ X)
    have hχ_one : ∀ x ∈ X, χ x = 1 := fun x hx ↦ mem_preimage.mp (interior_subset (hχ_int hx))
    have hmu0 : (mu : Measure (ℝ × EuclideanSpace ℝ (Fin n))) = 0 := by
      have hm := (mem_massMeasuresOn_iff.mp hmu).1
      rw [ENNReal.ofReal_zero] at hm
      exact Measure.measure_univ_eq_zero.mp hm
    have heq_q : ∀ q : MvPolynomial (Fin n) ℚ,
        ∫ x, χ x * evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x ∂(nu : Measure _) =
          ∫ x, χ x * evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) x ∂(lam : Measure _) := by
      intro q
      let u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
        fun p ↦ χ p.2 * evalStatePoly (MvPolynomial.map (algebraMap ℚ ℝ) q) p.2
      have hu_cd : ContDiff ℝ 1 u :=
        ((hχ_cd.of_le (by simp)).mul ((contDiff_evalStatePoly _).of_le (by simp))).comp contDiff_snd
      have hrel := hid u hu_cd
      simp only [u, hmu0, integral_zero_measure] at hrel
      exact sub_eq_zero.mp hrel.symm
    have hlamX : (lam : Measure _) Xᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hXsub) (mem_probMeasuresOn_iff.mp hlam)
    have hfin : lam.toFiniteMeasure = nu.toFiniteMeasure :=
      finMeasure_eq_of_forall_rat_poly_integral_eq hX hχ_cd hχ_supp hχ_one
        lam.mass_toFiniteMeasure.le hlamX nu.mass_toFiniteMeasure.le
        (mem_probMeasuresOn_iff.mp hnu) fun q ↦ (heq_q q).symm
    have hlam_nu : lam = nu := Subtype.ext (congrArg FiniteMeasure.toMeasure hfin)
    refine ⟨fun _ ↦ lam, fun _ _ ↦ mem_probMeasuresOn_iff.mpr hlamX, continuousOn_const,
      measurable_const, ⟨measurable_const, hf.continuous.measurable, by simp, by simp,
      fun φ _ _ _ ↦ ?_⟩, fun B _ ↦ ?_, rfl, hlam_nu⟩
    · simp
    · have hvol : volume (Icc (0 : ℝ) 0) = 0 := by simp
      rw [hmu0, Measure.restrict_eq_zero.mpr hvol]
      simp
  · obtain ⟨_, _, _, μ_t, _, _, _, _, _, _, hsupp, hcont, hmeas, _, hce, hrec, h0, hT_eq⟩ :=
      exists_continuous_liouville_disintegration hTpos hf hX hXsub hlam hnu hmu hid
    exact ⟨μ_t, hsupp, hcont, hmeas, hce, hrec, h0, hT_eq⟩

/-- Under `IsUniqueForwardODE f`, `f ∈ C¹`, compact invariant `X`, and `0 ≤ T`, any measure
triple `(lam, mu, nu)` satisfying `IsRelaxedMeasuresIdentity f T lam mu nu` forces
`nu = pushforwardCurve f lam T`. -/
theorem pushforward_of_isRelaxedMeasuresIdentity
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {lam nu : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hlam : lam ∈ probMeasuresOn X₀) (hnu : nu ∈ probMeasuresOn X)
    {mu : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hmu : mu ∈ massMeasuresOn T (Icc 0 T ×ˢ X))
    (hid : IsRelaxedMeasuresIdentity f T lam mu nu) :
    nu = pushforwardCurve f lam T := by
  have hXsub : X₀ ⊆ X := fun x₀ hx₀ ↦ by
    simpa only [odeFlow_zero] using hinv x₀ hx₀ 0 ⟨le_rfl, hT⟩
  rcases hT.eq_or_lt with rfl | hTpos
  · obtain ⟨μ_t, _, _, _, _, _, h0, hT_eq⟩ :=
      liouville_characterization le_rfl hf hX hXsub hlam hnu hmu hid
    have hlam_nu : nu = lam := hT_eq.symm.trans h0
    rw [hlam_nu, pushforwardCurve_def]
    ext s hs
    rw [ProbabilityMeasure.toMeasure_map]
    simp [odeFlow_zero]
  · obtain ⟨v, L_lip, Φ, μ_t, hv_cont, hv_lip, _, hΦ_id, hΦ_deriv, hagree, _, hcont, _,
      hce_v, _, _, h0, hT_eq⟩ :=
      exists_continuous_liouville_disintegration hTpos hf hX hXsub hlam hnu hmu hid
    have hflow := MeasureTheory.eq_map_flow_of_isContinuityEquation hv_cont hv_lip hΦ_id hΦ_deriv
      (ν := fun t ↦ (μ_t t).toFiniteMeasure) hce_v hcont ⟨hTpos.le, le_rfl⟩
    rw [h0, hT_eq] at hflow
    have hflow' : (nu : Measure _) = (lam : Measure _).map (Φ 0 T) := hflow
    have hmem : ∀ᵐ x₀ ∂(lam : Measure _), x₀ ∈ X₀ := mem_ae_iff.mpr hlam
    have hae : (fun x₀ ↦ Φ 0 T x₀) =ᵐ[(lam : Measure _)] (fun x₀ ↦ odeFlow f x₀ T) :=
      hmem.mono fun x₀ hx₀ ↦ (hagree huniq hinv x₀ hx₀ T ⟨hTpos.le, le_rfl⟩).symm
    have hmap : (lam : Measure _).map (Φ 0 T) = (lam : Measure _).map (odeFlow f · T) :=
      Measure.map_congr hae
    ext s hs
    rw [hflow', hmap, ← ProbabilityMeasure.toMeasure_map, ← pushforwardCurve_def]

/-- **Proposition**: for `0 ≤ T`, `f ∈ C¹` with
`IsUniqueForwardODE f`, compact trajectory-invariant `X`, and `g` continuous on `X`, the primal
maximal expectation `p⋆` equals the relaxed measure linear program value
`primalMeasureMaxExpectation`. -/
theorem max_expectation_measures
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} :
    primalMaxExpectation f X₀ T g h c = primalMeasureMaxExpectation f X₀ X T g h c := by
  refine le_antisymm
    (primalMaxExpectation_le_primalMeasureMaxExpectation hT hf huniq hX hinv hg) ?_
  rw [primalMeasureMaxExpectation_le_iff]
  intro μ₀ μ ν hadm
  rcases hadm with ⟨hμ₀, hν, hμ, hid, hmom⟩
  have hpush : ν = pushforwardCurve f μ₀ T :=
    pushforward_of_isRelaxedMeasuresIdentity hT hf huniq hX hinv hμ₀ hν hμ hid
  obtain ⟨_, _, _, Φ, _, _, _, _, _, _, _, _, _, _, _, _, hΦ_cont, hagree⟩ :=
    exists_cutoff_velocity_and_flow hX hT hf
  have hmem : ∀ᵐ x₀ ∂(μ₀ : Measure _), x₀ ∈ X₀ := mem_ae_iff.mpr hμ₀
  have haeT : AEMeasurable (fun x₀ ↦ odeFlow f x₀ T) (μ₀ : Measure _) :=
    (hΦ_cont.comp (continuous_const.prodMk continuous_id)).aemeasurable.congr
      (hmem.mono fun x₀ hx₀ ↦ (hagree huniq hinv x₀ hx₀ T ⟨hT, le_rfl⟩).symm)
  have hg_ae_nu : AEStronglyMeasurable g ((μ₀ : Measure _).map (fun x₀ ↦ odeFlow f x₀ T)) := by
    have hrest := hg.aestronglyMeasurable
      (μ := (μ₀ : Measure _).map (fun x₀ ↦ odeFlow f x₀ T)) hX.measurableSet
    have hνX : ((μ₀ : Measure _).map (fun x₀ ↦ odeFlow f x₀ T)) Xᶜ = 0 := by
      rw [← ProbabilityMeasure.toMeasure_map, ← pushforwardCurve_def, ← hpush]
      exact mem_probMeasuresOn_iff.mp hν
    rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hνX)] at hrest
  have hg_int : Integrable (fun x₀ ↦ g (odeFlow f x₀ T)) (μ₀ : Measure _) := by
    have hmeas : AEStronglyMeasurable (fun x₀ ↦ g (odeFlow f x₀ T)) (μ₀ : Measure _) :=
      hg_ae_nu.comp_aemeasurable haeT
    rcases X₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exfalso
      have h1 : (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) Set.univ = 1 := measure_univ
      rw [mem_probMeasuresOn_iff, compl_empty] at hμ₀
      exact zero_ne_one (hμ₀.symm.trans h1)
    · obtain ⟨Cg, hCg⟩ := hX.exists_bound_of_continuousOn hg
      refine (integrable_const Cg).mono' hmeas ?_
      filter_upwards [hmem] with y hy
      exact hCg (odeFlow f y T) (hinv y hy T ⟨hT, le_rfl⟩)
  have hint_eq : ∫ x, g x ∂(ν : Measure _) = ∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) := by
    rw [hpush, pushforwardCurve_def, ProbabilityMeasure.toMeasure_map]
    exact integral_map haeT hg_ae_nu
  rw [hint_eq]
  exact le_primalMaxExpectation_of_admissible ⟨hμ₀, hmom, hg_int⟩

end PublicTheorems

end Papers.arxiv_2209_07432
