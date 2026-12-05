module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Aloisio, S. L. Carvalho, C. R. de
   Oliveira, E. Souza, "On spectral measures and convergence rates in von Neumann's Ergodic
   Theorem", arXiv:2209.05290, https://arxiv.org/abs/2209.05290, DOI:
   https://doi.org/10.1007/s00605-023-01928-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2209_05290.KoopmanOperator

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Bilateral Bernoulli Shift and Walsh–Rademacher Lebesgue Spectrum

To instantiate the Koopman ergodic irregularity theorem unconditionally on a non-atomic Polish Borel
probability space with separable `L²` Hilbert space, this module constructs the bilateral
`(1 / 2, 1 / 2)` Bernoulli shift `bilateralBernoulliShift` on Cantor space `ℤ → Bool` equipped with
`bilateralBernoulliMeasure`, builds the Walsh–Rademacher orthonormal characters `walshLp`, proves
that nonempty Walsh characters have exact normalized Haar spectral measure `Circle.haarCircle`, and
deduces `hasPurelyACKoopmanOnZeroMean_bilateralBernoulliShift`, full unit-circle spectrum, and
accumulation of the spectrum at `1`, all proved under standard Lean axioms.

## Main declarations

- Bilateral Bernoulli space and shift: `coinMeasure`, `coinMeasure_def`, `coinMeasure_singleton`,
  `instIsProbabilityMeasureCoinMeasure`, `bilateralBernoulliMeasure`,
  `bilateralBernoulliMeasure_def`, `instIsProbabilityMeasureBilateralBernoulliMeasure`,
  `instNoAtomsBilateralBernoulliMeasure`, `separableSpace_lp_bilateralBernoulliMeasure`,
  `bilateralBernoulliShift`, `bilateralBernoulliShift_def`, `bilateralBernoulliShift_apply`,
  `iterate_bilateralBernoulliShift_apply`, `measurePreserving_bilateralBernoulliShift`.
- Walsh–Rademacher characters and Lebesgue spectrum on `zeroMeanSubspace`: `walshFun`,
  `walshFun_def`, `continuous_walshFun`, `walshLp`, `walshLp_def`, `coeFn_walshLp`,
  `walshLp_empty`, `walshLp_mem_zeroMeanSubspace`, `inner_walshLp`, `orthonormal_walshLp`,
  `span_walshLp_closure_eq_top`, `zeroMeanSubspace_subset_closure_span_walshLp_nonempty`,
  `shiftFinset`, `pow_koopmanUnitary_bilateralBernoulliShift_walshLp`,
  `inner_pow_koopmanUnitary_bilateralBernoulliShift_walshLp`,
  `circleSpectralPVM_diag_walshLp_of_nonempty`,
  `hasPurelyACKoopmanOnZeroMean_bilateralBernoulliShift`,
  `spectrum_koopmanUnitary_bilateralBernoulliShift`,
  `accPt_one_spectrum_koopmanUnitary_bilateralBernoulliShift`.

## Source correspondence

Corresponds to Section 2, Remark 6(i) (line 297, Bernoulli shift realization) of
`sn-article.tex` (`arXiv:2209.05290`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_05290

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped InnerProductSpace ENNReal

/-! ### Bilateral `(1 / 2, 1 / 2)` Bernoulli shift on Cantor space `ℤ → Bool` -/

/-- Fair `(1 / 2, 1 / 2)` coin-flip probability measure on `Bool`. -/
def coinMeasure : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

/-- Definitional equality for `coinMeasure`. -/
theorem coinMeasure_def :
    coinMeasure = (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := (rfl)

/-- Every singleton `{b}` in `Bool` has `coinMeasure` mass `1 / 2`. -/
@[simp] theorem coinMeasure_singleton (b : Bool) : coinMeasure {b} = 1 / 2 := by
  rw [coinMeasure_def, smul_apply, add_apply, smul_eq_mul]; cases b <;> simp

/-- `coinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure where
  measure_univ := by
    have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
    rw [huniv, measure_union (by simp) (measurableSet_singleton true),
      coinMeasure_singleton, coinMeasure_singleton]
    simpa using ENNReal.inv_two_add_inv_two

/-- Two-sided i.i.d. `(1 / 2, 1 / 2)` Bernoulli product measure on Cantor space `ℤ → Bool`. -/
def bilateralBernoulliMeasure : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ coinMeasure

/-- Definitional equality for `bilateralBernoulliMeasure`. -/
theorem bilateralBernoulliMeasure_def :
    bilateralBernoulliMeasure = Measure.infinitePi fun _ : ℤ ↦ coinMeasure := (rfl)

/-- `bilateralBernoulliMeasure` is a probability measure on `ℤ → Bool`. -/
instance instIsProbabilityMeasureBilateralBernoulliMeasure :
    IsProbabilityMeasure bilateralBernoulliMeasure := by
  rw [bilateralBernoulliMeasure_def]; infer_instance

/-- `bilateralBernoulliMeasure` is non-atomic (`NullSingletonClass`). -/
instance instNoAtomsBilateralBernoulliMeasure :
    NullSingletonClass bilateralBernoulliMeasure where
  measure_singleton ω := by
    have hbound (N : ℕ) : bilateralBernoulliMeasure {ω} ≤ (1 / 2 : ℝ≥0∞) ^ N := by
      let FN : Finset ℤ := (Finset.range N).map ⟨Int.ofNat, Int.ofNat_injective⟩
      have hsub : ({ω} : Set (ℤ → Bool)) ⊆ Set.pi (FN : Set ℤ) (fun k ↦ {ω k}) :=
        fun x hx k _ ↦ by rw [mem_singleton_iff.1 hx, mem_singleton_iff]
      refine (measure_mono hsub).trans ?_
      rw [bilateralBernoulliMeasure_def,
        Measure.infinitePi_pi _ (fun k _ ↦ measurableSet_singleton (ω k))]
      simp [FN]
    exact le_antisymm
      (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) hbound) zero_le

/-- The Hilbert space `Lp ℂ 2 bilateralBernoulliMeasure` on Cantor space `ℤ → Bool` is separable. -/
theorem separableSpace_lp_bilateralBernoulliMeasure :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 bilateralBernoulliMeasure) :=
  (ContinuousMap.toLp_denseRange (p := 2) ℂ bilateralBernoulliMeasure ℂ
    ENNReal.ofNat_ne_top).separableSpace
    (ContinuousMap.toLp (E := ℂ) 2 bilateralBernoulliMeasure ℂ).continuous

/-- Bilateral Bernoulli shift measurable equivalence on `ℤ → Bool`, reindexing coordinates along
`Equiv.addRight (1 : ℤ)`. -/
def bilateralBernoulliShift : (ℤ → Bool) ≃ᵐ (ℤ → Bool) :=
  MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) (Equiv.addRight (1 : ℤ))

/-- Definitional equality for `bilateralBernoulliShift`. -/
theorem bilateralBernoulliShift_def :
    bilateralBernoulliShift =
      MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) (Equiv.addRight (1 : ℤ)) := (rfl)

@[simp, grind =] theorem bilateralBernoulliShift_apply (ω : ℤ → Bool) (k : ℤ) :
    bilateralBernoulliShift ω k = ω (k - 1) := by
  have hk : k = Equiv.addRight (1 : ℤ) (k - 1) := by simp
  conv_lhs =>
    rw [hk, bilateralBernoulliShift_def, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply]

/-- Evaluating the `j`-fold iterate of `bilateralBernoulliShift` shifts the index by `-j`. -/
@[simp] theorem iterate_bilateralBernoulliShift_apply (j : ℕ) (ω : ℤ → Bool) (k : ℤ) :
    ((bilateralBernoulliShift : (ℤ → Bool) → (ℤ → Bool))^[j] ω) k = ω (k - (j : ℤ)) := by
  induction j generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', bilateralBernoulliShift_apply, ih]; congr 1; omega

/-- `bilateralBernoulliShift` preserves `bilateralBernoulliMeasure`. -/
theorem measurePreserving_bilateralBernoulliShift :
    MeasurePreserving bilateralBernoulliShift
      bilateralBernoulliMeasure bilateralBernoulliMeasure := by
  refine ⟨bilateralBernoulliShift.measurable, ?_⟩
  rw [bilateralBernoulliMeasure_def, bilateralBernoulliShift_def]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ ↦ coinMeasure) (Equiv.addRight (1 : ℤ))

/-! ### Walsh–Rademacher characters and Lebesgue spectrum on `zeroMeanSubspace` -/

/-- Walsh–Rademacher character on `ℤ → Bool` associated with a finite coordinate set `S : Finset ℤ`:
`walshFun S ω = ∏ k ∈ S, (if ω k then -1 else 1)`. -/
def walshFun (S : Finset ℤ) (ω : ℤ → Bool) : ℂ :=
  ∏ k ∈ S, (if ω k then (-1 : ℂ) else (1 : ℂ))

/-- Definitional equality for `walshFun`. -/
theorem walshFun_def (S : Finset ℤ) (ω : ℤ → Bool) :
    walshFun S ω = ∏ k ∈ S, (if ω k then (-1 : ℂ) else (1 : ℂ)) := (rfl)

@[simp] private lemma walshFun_empty (ω : ℤ → Bool) : walshFun ∅ ω = 1 := by
  rw [walshFun_def, Finset.prod_empty]

private lemma star_rademacher (b : Bool) :
    star (if b then (-1 : ℂ) else (1 : ℂ)) = (if b then (-1 : ℂ) else (1 : ℂ)) := by
  cases b <;> simp

private lemma mul_self_rademacher (b : Bool) :
    (if b then (-1 : ℂ) else (1 : ℂ)) * (if b then (-1 : ℂ) else (1 : ℂ)) = 1 := by
  cases b <;> norm_num

private lemma star_walshFun (S : Finset ℤ) (ω : ℤ → Bool) :
    star (walshFun S ω) = walshFun S ω := by
  rw [walshFun_def, star_prod]; exact Finset.prod_congr rfl fun k _ ↦ star_rademacher (ω k)

private lemma walshFun_mul (S S' : Finset ℤ) (ω : ℤ → Bool) :
    walshFun S ω * walshFun S' ω = walshFun (symmDiff S S') ω := by
  classical
  let r : ℤ → ℂ := fun k ↦ if ω k then (-1 : ℂ) else (1 : ℂ)
  change (∏ k ∈ S, r k) * (∏ k ∈ S', r k) = ∏ k ∈ symmDiff S S', r k
  have hS : ∏ k ∈ S, r k = (∏ k ∈ S \ S', r k) * (∏ k ∈ S ∩ S', r k) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S S'), Finset.sdiff_union_inter]
  have hS' : ∏ k ∈ S', r k = (∏ k ∈ S' \ S, r k) * (∏ k ∈ S ∩ S', r k) := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter S' S),
      Finset.sdiff_union_inter]
  have hsq : (∏ k ∈ S ∩ S', r k) * (∏ k ∈ S ∩ S', r k) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ ↦ mul_self_rademacher (ω k)
  have hdisj : Disjoint (S \ S') (S' \ S) :=
    Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ (Finset.mem_sdiff.1 hk₁).2 (Finset.mem_sdiff.1 hk₂).1
  rw [hS, hS', mul_mul_mul_comm, hsq, mul_one, Finset.symmDiff_def, Finset.prod_union hdisj]

/-- Every Walsh–Rademacher character `walshFun S` is continuous on Cantor space `ℤ → Bool`. -/
@[fun_prop] theorem continuous_walshFun (S : Finset ℤ) : Continuous (walshFun S) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have heq : walshFun ∅ = fun _ : ℤ → Bool ↦ (1 : ℂ) := funext walshFun_empty
    rw [heq]; exact continuous_const
  | insert k s hk ih =>
    have heq : walshFun (insert k s) =
        fun ω : ℤ → Bool ↦ ((fun b : Bool ↦ if b then (-1 : ℂ) else (1 : ℂ)) (ω k)) *
          walshFun s ω := by
      ext ω; rw [walshFun_def, Finset.prod_insert hk, ← walshFun_def]
    have hr : Continuous (fun b : Bool ↦ if b then (-1 : ℂ) else (1 : ℂ)) :=
      continuous_of_discreteTopology
    rw [heq]; exact (hr.comp (continuous_apply k)).mul ih

private def walshCont (S : Finset ℤ) : C(ℤ → Bool, ℂ) := ⟨walshFun S, continuous_walshFun S⟩

/-- Walsh–Rademacher character in `Lp ℂ 2 bilateralBernoulliMeasure` indexed by `S : Finset ℤ`. -/
def walshLp (S : Finset ℤ) : Lp ℂ 2 bilateralBernoulliMeasure :=
  ContinuousMap.toLp (E := ℂ) 2 bilateralBernoulliMeasure ℂ (walshCont S)

/-- Definitional characterization of `walshLp` via `ContinuousMap.toLp`. -/
theorem walshLp_def (S : Finset ℤ) :
    walshLp S = ContinuousMap.toLp (E := ℂ) 2 bilateralBernoulliMeasure ℂ
      ⟨walshFun S, continuous_walshFun S⟩ := (rfl)

/-- Almost-everywhere evaluation of `walshLp S` agrees with `walshFun S`. -/
theorem coeFn_walshLp (S : Finset ℤ) :
    ⇑(walshLp S) =ᵐ[bilateralBernoulliMeasure] walshFun S :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) bilateralBernoulliMeasure (walshCont S)

/-- At `S = ∅`, `walshLp ∅` equals `constLp bilateralBernoulliMeasure 1`. -/
@[simp] theorem walshLp_empty : walshLp ∅ = constLp bilateralBernoulliMeasure 1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_walshLp ∅, coeFn_constLp bilateralBernoulliMeasure 1] with ω h₁ h₂
  rw [h₁, h₂, walshFun_empty]

private lemma integral_rademacher_coord (k : ℤ) :
    ∫ ω : ℤ → Bool, (if ω k then (-1 : ℂ) else (1 : ℂ)) ∂bilateralBernoulliMeasure = 0 := by
  let g : Bool → ℂ := fun b ↦ if b then (-1 : ℂ) else (1 : ℂ)
  have hmp : MeasurePreserving (Function.eval k) bilateralBernoulliMeasure coinMeasure := by
    rw [bilateralBernoulliMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℤ ↦ coinMeasure) k
  have hmap : ∫ ω : ℤ → Bool, g (ω k) ∂bilateralBernoulliMeasure =
      ∫ b : Bool, g b ∂coinMeasure := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable]
  change ∫ ω : ℤ → Bool, g (ω k) ∂bilateralBernoulliMeasure = 0
  rw [hmap, integral_fintype Integrable.of_finite]
  have hreal (b : Bool) : coinMeasure.real {b} = (1 / 2 : ℝ) := by
    rw [measureReal_def, coinMeasure_singleton]; norm_num
  simp [hreal, g]

private lemma integral_walshFun (S : Finset ℤ) :
    ∫ ω : ℤ → Bool, walshFun S ω ∂bilateralBernoulliMeasure = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hS]
    obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.2 hS
    let g : Bool → ℂ := fun b ↦ if b then (-1 : ℂ) else (1 : ℂ)
    have hindep_all : iIndepFun (fun (k : ℤ) (ω : ℤ → Bool) ↦ g (ω k))
        bilateralBernoulliMeasure := by
      rw [bilateralBernoulliMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ coinMeasure)
        (X := fun _ : ℤ ↦ g) (fun _ ↦ measurable_of_finite _)
    have hindep_S : iIndepFun (fun (i : S) (ω : ℤ → Bool) ↦ g (ω i.1))
        bilateralBernoulliMeasure := hindep_all.precomp Subtype.val_injective
    have hprod_eq : (fun ω : ℤ → Bool ↦ walshFun S ω) = fun ω : ℤ → Bool ↦ ∏ i : S, g (ω i.1) := by
      ext ω; rw [walshFun_def, ← Finset.prod_coe_sort S (fun k ↦ g (ω k))]
    rw [hprod_eq, hindep_S.integral_fun_prod_eq_prod_integral
      (fun i ↦ ((measurable_of_finite g).comp (measurable_pi_apply i.1)).aestronglyMeasurable)]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨k₀, hk₀⟩ : S)) (integral_rademacher_coord k₀)

/-- Every nonempty Walsh–Rademacher character has zero mean and belongs to
`zeroMeanSubspace bilateralBernoulliMeasure`. -/
theorem walshLp_mem_zeroMeanSubspace {S : Finset ℤ} (hS : S.Nonempty) :
    walshLp S ∈ zeroMeanSubspace bilateralBernoulliMeasure := by
  rw [mem_zeroMeanSubspace_iff, integral_congr_ae (coeFn_walshLp S), integral_walshFun,
    ite_eq_right_iff.2 fun h ↦ absurd h hS.ne_empty]

/-- Orthonormality inner-product formula for Walsh–Rademacher characters in
`Lp ℂ 2 bilateralBernoulliMeasure`. -/
theorem inner_walshLp (S S' : Finset ℤ) :
    ⟪walshLp S, walshLp S'⟫_ℂ = if S = S' then 1 else 0 := by
  classical
  rw [walshLp_def, walshLp_def, ContinuousMap.inner_toLp]
  have hcongr : ∫ ω : ℤ → Bool,
      (⟨walshFun S', continuous_walshFun S'⟩ : C(ℤ → Bool, ℂ)) ω *
        (starRingEnd ℂ) ((⟨walshFun S, continuous_walshFun S⟩ : C(ℤ → Bool, ℂ)) ω)
        ∂bilateralBernoulliMeasure =
      ∫ ω : ℤ → Bool, walshFun (symmDiff S S') ω ∂bilateralBernoulliMeasure := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [ContinuousMap.coe_mk, starRingEnd_apply]; rw [star_walshFun, mul_comm, walshFun_mul]
  rw [hcongr, integral_walshFun]; simp

/-- The Walsh–Rademacher family `walshLp` is orthonormal in `Lp ℂ 2 bilateralBernoulliMeasure`. -/
theorem orthonormal_walshLp : Orthonormal ℂ walshLp := orthonormal_iff_ite.2 inner_walshLp

private def walshSubalgebra : StarSubalgebra ℂ C(ℤ → Bool, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range walshCont)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range walshCont) ≤ star (Algebra.adjoin ℂ (Set.range walshCont))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨S, rfl⟩
    exact Algebra.subset_adjoin ⟨S, ContinuousMap.ext fun ω ↦ (star_walshFun S ω).symm⟩

private lemma walshSubalgebra_coe :
    Subalgebra.toSubmodule walshSubalgebra.toSubalgebra =
      Submodule.span ℂ (Set.range walshCont) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ ↦ id) ⟨∅, ?_⟩ ?_ hx
  · ext ω; exact walshFun_empty ω
  · rintro _ _ _ _ ⟨S, rfl⟩ ⟨S', rfl⟩
    exact ⟨symmDiff S S', ContinuousMap.ext fun ω ↦ (walshFun_mul S S' ω).symm⟩

private lemma span_walshCont_closure_eq_top :
    (Submodule.span ℂ (Set.range walshCont)).topologicalClosure = ⊤ := by
  have hsep : walshSubalgebra.SeparatesPoints := by
    intro ω₁ ω₂ hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    refine ⟨⇑(walshCont {k}), ⟨walshCont {k}, Algebra.subset_adjoin ⟨{k}, rfl⟩, rfl⟩, ?_⟩
    change walshFun {k} ω₁ ≠ walshFun {k} ω₂
    rw [walshFun_def, walshFun_def, Finset.prod_singleton, Finset.prod_singleton]
    cases h₁ : ω₁ k <;> cases h₂ : ω₂ k
    · exact absurd (h₁.trans h₂.symm) hk
    · norm_num
    · norm_num
    · exact absurd (h₁.trans h₂.symm) hk
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    walshSubalgebra hsep
  rw [← walshSubalgebra_coe]
  exact congrArg (fun A : StarSubalgebra ℂ C(ℤ → Bool, ℂ) ↦ A.toSubalgebra.toSubmodule) htop

/-- The `ℂ`-linear span of all Walsh–Rademacher characters `walshLp S` is dense in
`Lp ℂ 2 bilateralBernoulliMeasure`. -/
theorem span_walshLp_closure_eq_top :
    (Submodule.span ℂ (Set.range walshLp)).topologicalClosure = ⊤ := by
  have hcl := (ContinuousMap.toLp_denseRange (p := 2) ℂ bilateralBernoulliMeasure ℂ
    ENNReal.ofNat_ne_top).topologicalClosure_map_submodule span_walshCont_closure_eq_top
  have hmap : (Submodule.span ℂ (Set.range walshCont)).map
      (ContinuousMap.toLp (E := ℂ) 2 bilateralBernoulliMeasure ℂ).toLinearMap =
      Submodule.span ℂ (Set.range walshLp) := by
    rw [LinearMap.map_span]; congr 1; ext f
    simp only [ContinuousLinearMap.coe_coe, mem_image, mem_range, exists_exists_eq_and]; rfl
  rwa [hmap] at hcl

/-- Every zero-mean observable in `zeroMeanSubspace bilateralBernoulliMeasure` lies in the closure
of the `ℂ`-linear span of nonempty Walsh–Rademacher characters `{walshLp S | S.Nonempty}`. -/
theorem zeroMeanSubspace_subset_closure_span_walshLp_nonempty :
    (zeroMeanSubspace bilateralBernoulliMeasure : Set (Lp ℂ 2 bilateralBernoulliMeasure)) ⊆
      closure (Submodule.span ℂ (walshLp '' {S : Finset ℤ | S.Nonempty}) :
        Set (Lp ℂ 2 bilateralBernoulliMeasure)) := by
  let e₀ : Lp ℂ 2 bilateralBernoulliMeasure := constLp bilateralBernoulliMeasure 1
  let Q : Lp ℂ 2 bilateralBernoulliMeasure →L[ℂ] Lp ℂ 2 bilateralBernoulliMeasure :=
    ContinuousLinearMap.id ℂ _ - (innerSL ℂ e₀).smulRight e₀
  have hQ_fix {f : Lp ℂ 2 bilateralBernoulliMeasure}
      (hf : f ∈ zeroMeanSubspace bilateralBernoulliMeasure) : Q f = f := by
    dsimp only [Q, e₀]
    rw [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_constLp_one_eq_zero_iff.2 hf, zero_smul, sub_zero]
  have hQ_span : (Submodule.span ℂ (Set.range walshLp)).map Q.toLinearMap ≤
      Submodule.span ℂ (walshLp '' {S : Finset ℤ | S.Nonempty}) := by
    rw [LinearMap.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨S, rfl⟩, rfl⟩
    by_cases hS : S = ∅
    · subst hS
      have hQe : Q e₀ = 0 := by
        dsimp only [Q, e₀]
        rw [sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_constLp_one_left,
          integral_constLp, one_smul, sub_self]
      change Q (walshLp ∅) ∈ _; rw [walshLp_empty, hQe]; exact Submodule.zero_mem _
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
      change Q (walshLp S) ∈ _; rw [hQ_fix (walshLp_mem_zeroMeanSubspace hne)]
      exact Submodule.subset_span ⟨S, hne, rfl⟩
  intro f hf
  have hcl_univ : f ∈ closure (Submodule.span ℂ (Set.range walshLp) :
      Set (Lp ℂ 2 bilateralBernoulliMeasure)) := by
    rw [← Submodule.topologicalClosure_coe, span_walshLp_closure_eq_top]; trivial
  have himg : Q f ∈ Q '' closure (Submodule.span ℂ (Set.range walshLp) :
      Set (Lp ℂ 2 bilateralBernoulliMeasure)) := ⟨f, hcl_univ, rfl⟩
  rw [hQ_fix hf] at himg
  exact closure_mono hQ_span (image_closure_subset_closure_image Q.continuous himg)

/-- Coordinate translation `S ↦ S.map (k ↦ k - j)` describing the `j`-step Koopman action of
`bilateralBernoulliShift` on Walsh–Rademacher indices. -/
def shiftFinset (j : ℕ) (S : Finset ℤ) : Finset ℤ :=
  S.map ⟨fun k : ℤ ↦ k - (j : ℤ), sub_left_injective⟩

@[simp] private lemma shiftFinset_zero (S : Finset ℤ) : shiftFinset 0 S = S := by
  ext k; simp [shiftFinset]

private lemma shiftFinset_ne_self_of_nonempty {S : Finset ℤ} (hS : S.Nonempty) {j : ℕ}
    (hj : 1 ≤ j) : shiftFinset j S ≠ S := by
  intro heq
  let m : ℤ := S.min' hS
  have hm : m - (j : ℤ) ∈ shiftFinset j S := Finset.mem_map.2 ⟨m, S.min'_mem hS, rfl⟩
  rw [heq] at hm; have := S.min'_le (m - (j : ℤ)) hm; omega

/-- The `j`-th power of the bilateral Bernoulli Koopman operator maps `walshLp S` to
`walshLp (shiftFinset j S)`. -/
theorem pow_koopmanUnitary_bilateralBernoulliShift_walshLp (j : ℕ) (S : Finset ℤ) :
    (koopmanUnitary bilateralBernoulliShift measurePreserving_bilateralBernoulliShift ^ j)
      (walshLp S) = walshLp (shiftFinset j S) := by
  refine Lp.ext ?_
  have hpow := coeFn_pow_koopmanUnitary bilateralBernoulliShift
    measurePreserving_bilateralBernoulliShift j (walshLp S)
  have hiter := measurePreserving_bilateralBernoulliShift.iterate j
  filter_upwards [hpow, hiter.quasiMeasurePreserving.ae_eq_comp (coeFn_walshLp S),
    coeFn_walshLp (shiftFinset j S)] with ω h₁ h₂ h₃
  rw [h₁, h₂, h₃]; dsimp only [Function.comp_apply, walshFun, shiftFinset]
  rw [Finset.prod_map]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [iterate_bilateralBernoulliShift_apply]; rfl

/-- Matrix elements of powers of the bilateral Bernoulli Koopman operator on a nonempty Walsh
character vanish for all `j ≥ 1` and equal `1` at `j = 0`. -/
theorem inner_pow_koopmanUnitary_bilateralBernoulliShift_walshLp {S : Finset ℤ}
    (hS : S.Nonempty) (j : ℕ) :
    ⟪walshLp S,
      (koopmanUnitary bilateralBernoulliShift measurePreserving_bilateralBernoulliShift ^ j)
        (walshLp S)⟫_ℂ = if j = 0 then 1 else 0 := by
  rw [pow_koopmanUnitary_bilateralBernoulliShift_walshLp, inner_walshLp]
  by_cases hj : j = 0
  · subst hj; simp
  · have hne : S ≠ shiftFinset j S :=
      fun heq ↦ shiftFinset_ne_self_of_nonempty hS (Nat.one_le_iff_ne_zero.2 hj) heq.symm
    simp [hj, hne]

private instance fact_zero_lt_one_real : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma fourier_natCast_toCircle_eq_pow (j : ℕ) (t : AddCircle (1 : ℝ)) :
    fourier (j : ℤ) t = (AddCircle.toCircle t : ℂ) ^ j := by
  induction j with
  | zero => simp
  | succ k ih => push_cast; rw [fourier_add, ih, fourier_one, pow_succ]

private lemma integral_pow_haarCircle (j : ℕ) :
    ∫ z : Circle, (z : ℂ) ^ j ∂Circle.haarCircle = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj; simp
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hj, Circle.integral_haarCircle]
    have hcongr : (fun t : AddCircle (1 : ℝ) ↦ (AddCircle.toCircle t : ℂ) ^ j) =
        ⇑(fourier (T := (1 : ℝ)) (j : ℤ)) :=
      funext fun t ↦ (fourier_natCast_toCircle_eq_pow j t).symm
    rw [hcongr]
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle (T := (1 : ℝ)))
      (fourier_add_half_inv_index (Int.natCast_ne_zero.2 hj) zero_lt_one)

private def pullbackAddCircleIntegralCLM (μ : Measure Circle) [IsFiniteMeasure μ] :
    C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ :=
  have hint (ψ : C(AddCircle (1 : ℝ), ℂ)) :
      Integrable (fun z : Circle ↦ ψ ((AddCircle.homeomorphCircle one_ne_zero).symm z)) μ :=
    .of_bound (by fun_prop) ‖ψ‖ (Eventually.of_forall fun _ ↦ ψ.norm_coe_le_norm _)
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ z : Circle, ψ ((AddCircle.homeomorphCircle one_ne_zero).symm z) ∂μ
      map_add' := fun ψ₁ ψ₂ ↦ integral_add (hint ψ₁) (hint ψ₂)
      map_smul' := fun c ψ ↦ by
        simpa [RingHom.id_apply] using
          integral_smul c (fun z : Circle ↦ ψ ((AddCircle.homeomorphCircle one_ne_zero).symm z)) }
    (μ.real Set.univ) fun ψ ↦ by
      refine (norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun _ ↦ ψ.norm_coe_le_norm _)).trans ?_; rw [mul_comm]

private lemma pullbackAddCircleIntegralCLM_apply (μ : Measure Circle) [IsFiniteMeasure μ]
    (ψ : C(AddCircle (1 : ℝ), ℂ)) :
    pullbackAddCircleIntegralCLM μ ψ =
      ∫ z : Circle, ψ ((AddCircle.homeomorphCircle one_ne_zero).symm z) ∂μ := rfl

private lemma eq_of_forall_integral_pow_circle_eq {μ₁ μ₂ : Measure Circle}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hpow : ∀ j : ℕ, ∫ z : Circle, (z : ℂ) ^ j ∂μ₁ = ∫ z : Circle, (z : ℂ) ^ j ∂μ₂) :
    μ₁ = μ₂ := by
  let L₁ := pullbackAddCircleIntegralCLM μ₁
  let L₂ := pullbackAddCircleIntegralCLM μ₂
  have htoCircle_symm (z : Circle) :
      AddCircle.toCircle ((AddCircle.homeomorphCircle one_ne_zero).symm z) = z := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z
  have hfourier_nat (j : ℕ) : L₁ (fourier (T := (1 : ℝ)) (j : ℤ)) =
      L₂ (fourier (T := (1 : ℝ)) (j : ℤ)) := by
    have hpt (z : Circle) :
        fourier (T := (1 : ℝ)) (j : ℤ) ((AddCircle.homeomorphCircle one_ne_zero).symm z) =
          (z : ℂ) ^ j := by rw [fourier_natCast_toCircle_eq_pow, htoCircle_symm]
    have h₁ : L₁ (fourier (T := (1 : ℝ)) (j : ℤ)) = ∫ z : Circle, (z : ℂ) ^ j ∂μ₁ := by
      rw [pullbackAddCircleIntegralCLM_apply]; exact integral_congr_ae (Eventually.of_forall hpt)
    have h₂ : L₂ (fourier (T := (1 : ℝ)) (j : ℤ)) = ∫ z : Circle, (z : ℂ) ^ j ∂μ₂ := by
      rw [pullbackAddCircleIntegralCLM_apply]; exact integral_congr_ae (Eventually.of_forall hpt)
    rw [h₁, h₂, hpow j]
  have hfourier_int (n : ℤ) : L₁ (fourier (T := (1 : ℝ)) n) = L₂ (fourier (T := (1 : ℝ)) n) := by
    rcases Int.eq_nat_or_neg n with ⟨j, rfl | rfl⟩
    · exact hfourier_nat j
    · have hconj (μ : Measure Circle) [IsFiniteMeasure μ] :
          pullbackAddCircleIntegralCLM μ (fourier (T := (1 : ℝ)) (-(j : ℤ))) =
            star (pullbackAddCircleIntegralCLM μ (fourier (T := (1 : ℝ)) (j : ℤ))) := by
        rw [pullbackAddCircleIntegralCLM_apply, pullbackAddCircleIntegralCLM_apply,
          ← starRingEnd_apply, ← integral_conj]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ fourier_neg)
      rw [hconj μ₁, hconj μ₂, hfourier_nat j]
  have hEq : L₁ = L₂ := by
    let E : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
      LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap
    have hclosed : IsClosed (E : Set C(AddCircle (1 : ℝ), ℂ)) :=
      isClosed_eq L₁.continuous L₂.continuous
    have hspan : Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) ≤ E := by
      rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact hfourier_int n
    ext ψ
    have hmem : ψ ∈ ((Submodule.span ℂ
        (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure :
          Set C(AddCircle (1 : ℝ), ℂ)) := by rw [span_fourier_closure_eq_top]; trivial
    rw [Submodule.topologicalClosure_coe] at hmem
    exact hclosed.closure_subset_iff.2 hspan hmem
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  let φ : C(Circle, ℂ) := g.toContinuousMap.realToRCLike ℂ
  let ψ : C(AddCircle (1 : ℝ), ℂ) :=
    φ.comp ⟨AddCircle.toCircle (T := (1 : ℝ)), AddCircle.continuous_toCircle⟩
  have hψ (z : Circle) : ψ ((AddCircle.homeomorphCircle one_ne_zero).symm z) = (g z : ℂ) := by
    change φ (AddCircle.toCircle ((AddCircle.homeomorphCircle one_ne_zero).symm z)) = (g z : ℂ)
    rw [htoCircle_symm]; rfl
  have hL := congrArg (fun F : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ ↦ F ψ) hEq
  have hint (μ : Measure Circle) [IsFiniteMeasure μ] :
      pullbackAddCircleIntegralCLM μ ψ = ((∫ z : Circle, g z ∂μ : ℝ) : ℂ) := by
    rw [pullbackAddCircleIntegralCLM_apply, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall hψ)
  rw [hint μ₁, hint μ₂] at hL; exact Complex.ofReal_injective hL

/-- For every nonempty `S : Finset ℤ`, the circle spectral measure of the bilateral Bernoulli
Koopman operator at `walshLp S` equals normalized Haar probability measure `Circle.haarCircle`. -/
theorem circleSpectralPVM_diag_walshLp_of_nonempty {S : Finset ℤ} (hS : S.Nonempty) :
    ((koopmanUnitary bilateralBernoulliShift
      measurePreserving_bilateralBernoulliShift).circleSpectralPVM
      (koopmanUnitary_mem_unitary bilateralBernoulliShift
        measurePreserving_bilateralBernoulliShift)).diag (walshLp S) = Circle.haarCircle :=
  eq_of_forall_integral_pow_circle_eq fun j ↦ by
    rw [← (koopmanUnitary bilateralBernoulliShift
        measurePreserving_bilateralBernoulliShift).inner_pow_eq_integral_circleSpectralPVM_diag
        (koopmanUnitary_mem_unitary bilateralBernoulliShift
          measurePreserving_bilateralBernoulliShift) j (walshLp S),
      inner_pow_koopmanUnitary_bilateralBernoulliShift_walshLp hS j, integral_pow_haarCircle j]

/-- The bilateral Bernoulli shift on `(ℤ → Bool, bilateralBernoulliMeasure)` has purely absolutely
continuous Koopman spectrum on `zeroMeanSubspace bilateralBernoulliMeasure`. -/
theorem hasPurelyACKoopmanOnZeroMean_bilateralBernoulliShift :
    HasPurelyACKoopmanOnZeroMean bilateralBernoulliShift
      measurePreserving_bilateralBernoulliShift := by
  let P := (koopmanUnitary bilateralBernoulliShift
    measurePreserving_bilateralBernoulliShift).circleSpectralPVM
    (koopmanUnitary_mem_unitary _ _)
  rw [hasPurelyACKoopmanOnZeroMean_iff]
  intro f hf; refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [P.diag_apply_eq_zero_iff hB f]
  let K : Submodule ℂ (Lp ℂ 2 bilateralBernoulliMeasure) := LinearMap.ker (P.proj B hB).toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℂ 2 bilateralBernoulliMeasure)) :=
    isClosed_eq (P.proj B hB).continuous continuous_const
  have hspan_le : Submodule.span ℂ (walshLp '' {S : Finset ℤ | S.Nonempty}) ≤ K := by
    rw [Submodule.span_le]; rintro _ ⟨S, hS, rfl⟩; change P.proj B hB (walshLp S) = 0
    rw [← P.diag_apply_eq_zero_iff hB (walshLp S),
      circleSpectralPVM_diag_walshLp_of_nonempty hS]; exact hB0
  exact hK_closed.closure_subset_iff.2 hspan_le
    (zeroMeanSubspace_subset_closure_span_walshLp_nonempty hf)

/-- The complex spectrum of the Koopman unitary operator of `bilateralBernoulliShift` is the entire
unit circle `Metric.sphere (0 : ℂ) 1`. -/
@[simp] theorem spectrum_koopmanUnitary_bilateralBernoulliShift :
    spectrum ℂ (koopmanUnitary bilateralBernoulliShift measurePreserving_bilateralBernoulliShift) =
      Metric.sphere (0 : ℂ) 1 := by
  let U := koopmanUnitary bilateralBernoulliShift measurePreserving_bilateralBernoulliShift
  let hU := koopmanUnitary_mem_unitary _ measurePreserving_bilateralBernoulliShift
  refine Subset.antisymm (fun z hz ↦ U.mem_unitSphere_of_mem_spectrum_of_mem_unitary hU hz)
    fun w₀ hw₀ ↦ ?_
  by_contra hnot
  let V : Set Circle := ((↑) : Circle → ℂ) ⁻¹' (spectrum ℂ U)ᶜ
  have hV_open : IsOpen V :=
    (spectrum.isClosed (𝕜 := ℂ) (a := U)).isOpen_compl.preimage continuous_subtype_val
  have hpos : Circle.haarCircle V ≠ 0 := hV_open.measure_ne_zero Circle.haarCircle ⟨⟨w₀, hw₀⟩, hnot⟩
  have hzero : Circle.haarCircle V = 0 := by
    have := U.isStarNormal_of_mem_unitary hU
    rw [← circleSpectralPVM_diag_walshLp_of_nonempty (Finset.singleton_nonempty (0 : ℤ)),
      ContinuousLinearMap.circleSpectralPVM_diag,
      Measure.map_apply (U.measurable_spectrumToCircle hU) hV_open.measurableSet]
    have hempty : U.spectrumToCircle hU ⁻¹' V = ∅ := by
      ext z; refine ⟨fun hz ↦ ?_, False.elim⟩
      change (U.spectrumToCircle hU z : ℂ) ∈ (spectrum ℂ U)ᶜ at hz
      rw [U.coe_spectrumToCircle hU z] at hz; exact hz z.2
    rw [hempty, measure_empty]
  exact hpos hzero

/-- Spectral value `1 : ℂ` is an accumulation point of the spectrum of the bilateral Bernoulli
Koopman operator. -/
theorem accPt_one_spectrum_koopmanUnitary_bilateralBernoulliShift :
    AccPt (1 : ℂ) (𝓟 (spectrum ℂ
      (koopmanUnitary bilateralBernoulliShift measurePreserving_bilateralBernoulliShift))) := by
  rw [spectrum_koopmanUnitary_bilateralBernoulliShift, ← Circle.spectrum_mulZUnitary]
  exact Circle.accPt_one_spectrum_mulZUnitary

end Papers.arxiv_2209_05290
