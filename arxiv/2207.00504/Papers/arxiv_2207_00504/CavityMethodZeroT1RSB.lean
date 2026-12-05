module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2207_00504.AlgorithmicEnsemble
public import Papers.arxiv_2207_00504.CavityMethod1RSB
public import Papers.arxiv_2207_00504.CavityMethodZeroTRS
public import Papers.arxiv_2207_00504.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Temperature 1RSB Cavity Formalism: Legendre Potential and Population Updates

This module formalizes parts 1-2 of the zero-temperature 1-step Replica Symmetry Breaking (1RSB)
cavity formalism (`arXiv:2207.00504v1`, Appendix B.2 `(274)-(308)`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Zero-`T` 1RSB Legendre potential and complexity (`(274)-(279)`)**: `zeroTLegendreSup1RSB`,
   `zeroTFreeEnergyFromPotential`, convexity, relation to `legendreSup1RSB`, and Legendre
   derivative attainment (`deriv_eq_of_zeroTLegendreSup1RSB_attained`).
2. **Population-level zero-`T` 1RSB updates and Dirac RS lift (`(287)-(308)`)**:
   `spPopVarUnnorm`, `spPopVarNorm`, `spPopVarMap`, `spPopFactorUnnorm`, `spPopFactorNorm`,
   `spPopFactorMap`, `zeroT1RSBPopVarUpdate`, `zeroT1RSBPopFactorUpdate`,
   `IsPopZeroT1RSBFixedPoint`, `zeroTDiracLift`, and `isPopZeroT1RSBFixedPoint_diracLift`.

Parts 3-4 (zero-`T` 1RSB potential, internal energy, differentiation identity `dΦ/dy = -U_{int}`,
complexity, RS collapse, Section V.1 admissibility, and errata refutations) are formalized in
`Papers.arxiv_2207_00504.CavityMethodZeroT1RSBThermo`.

## Source correspondence

* `sections/cavity_method_equations.tex:272-315`.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset MeasureTheory ProbabilityTheory

/-- Almost-everywhere support on `IsIntProbOn S` lifts to the `n`-fold product measure. -/
theorem ae_pi_isIntProbOn {n : ℕ} {S : Finset ℤ} {μ : Measure (ℤ → ℝ)}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ p ∂μ, IsIntProbOn S p) :
    ∀ᵐ pVec : Fin n → (ℤ → ℝ) ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ i, IsIntProbOn S (pVec i) :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hμ

/-- The set of integer probability distributions supported on `S` is measurable in `ℤ → ℝ`. -/
theorem measurableSet_isIntProbOn (S : Finset ℤ) :
    MeasurableSet {f : ℤ → ℝ | IsIntProbOn S f} := by
  have heq : {f : ℤ → ℝ | IsIntProbOn S f} =
      ((⋂ z : ℤ, {f : ℤ → ℝ | 0 ≤ f z}) ∩ ⋂ z ∉ S, {f : ℤ → ℝ | f z = 0}) ∩
        {f : ℤ → ℝ | ∑ z ∈ S, f z = 1} := by
    ext f
    simp only [isIntProbOn_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  exact heq ▸ ((MeasurableSet.iInter fun z ↦ measurableSet_le measurable_const
    (measurable_pi_apply z)).inter (MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply z))).inter
    ((measurableSet_singleton (1 : ℝ)).preimage
      (Finset.measurable_fun_sum S fun z _ ↦ measurable_pi_apply z))

/-- Finite product of Dirac measures equals the Dirac measure at the tuple. -/
theorem measure_pi_dirac {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (x : ι → α) : (Measure.pi fun i ↦ Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq (μ := fun i ↦ Measure.dirac (x i)) fun s hs ↦ ?_
  classical
  by_cases hx : x ∈ Set.pi Set.univ s
  · rw [Measure.dirac_apply_of_mem hx]
    simp [fun i ↦ Measure.dirac_apply_of_mem (hx i (Set.mem_univ i))]
  · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hx]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp (Set.mem_univ_pi.not.mp hx)
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by
      rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀])).symm

private lemma map_finsetSum_smul_dirac {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (t : Finset ι) (c : ι → ENNReal) (x : ι → α) {g : α → β} (hg : Measurable g) :
    Measure.map g (∑ i ∈ t, c i • Measure.dirac (x i)) =
      ∑ i ∈ t, c i • Measure.dirac (g (x i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Measure.map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hg,
      Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg, ih]

/-- Bochner integral of a measurable function against a finite nonnegative Dirac mixture. -/
theorem integral_finsetSum_ofReal_dirac {ι α : Type*} [MeasurableSpace α]
    (t : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (x : ι → α)
    {f : α → ℝ} (hf : Measurable f) :
    (∫ a, f a ∂(∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i))) =
      ∑ i ∈ t, w i * f (x i) := by
  classical
  have hmem : ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ w i) →
      Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) ∧
      (∫ a, f a ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i))) =
        ∑ i ∈ s, w i * f (x i) := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hws := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      have hint : Integrable f (ENNReal.ofReal (w a) • Measure.dirac (x a)) :=
        (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨hint.add_measure hws.1, ?_⟩
      rw [integral_add_measure hint hws.1, integral_smul_measure,
        integral_dirac' _ _ hf.stronglyMeasurable,
        ENNReal.toReal_ofReal (hs a (Finset.mem_insert_self a s)), smul_eq_mul, hws.2]
  exact (hmem t hw).2

private lemma measure_coe_finset_sum {ι α : Type*} [MeasurableSpace α] (t : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ t, μ i) A = ∑ i ∈ t, μ i A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Product of coordinate Kronecker deltas on a finite subtype tuple equals the tuple indicator. -/
theorem prod_ite_subtype_eq_one {d : ℕ} {α : Type*} [DecidableEq α] {S : Finset α}
    (v₀ v : Fin d → ↥S) :
    (∏ i : Fin d, if (v i).1 = (v₀ i).1 then (1 : ℝ) else 0) = if v = v₀ then 1 else 0 := by
  by_cases h : v = v₀
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-! ### 1. Zero-Temperature 1RSB Legendre Potential and Complexity `(274)-(279)` -/

section ZeroTLegendre

/-- Zero-temperature 1RSB potential as a Legendre transform `⨆ E, Σ_e(E) - y * E` (`(274)`). -/
noncomputable def zeroTLegendreSup1RSB (sigmaE : ℝ → ℝ) (y : ℝ) : ℝ := ⨆ E : ℝ, sigmaE E - y * E
/-- Definitional unfolding of `zeroTLegendreSup1RSB`. -/
theorem zeroTLegendreSup1RSB_def (sigmaE : ℝ → ℝ) :
    zeroTLegendreSup1RSB sigmaE = fun y ↦ ⨆ E : ℝ, sigmaE E - y * E := by rfl
/-- Pointwise evaluation of `zeroTLegendreSup1RSB`. -/
@[simp, grind =] theorem zeroTLegendreSup1RSB_apply (sigmaE : ℝ → ℝ) (y : ℝ) :
    zeroTLegendreSup1RSB sigmaE y = ⨆ E : ℝ, sigmaE E - y * E := by rfl

/-- Zero-temperature 1RSB free energy `F_e^{1rsb}(y) = -Φ_e^{1rsb}(y) / y` (`(274)`). -/
noncomputable def zeroTFreeEnergyFromPotential (Phi y : ℝ) : ℝ := -Phi / y
/-- Definitional unfolding of `zeroTFreeEnergyFromPotential`. -/
theorem zeroTFreeEnergyFromPotential_def :
    zeroTFreeEnergyFromPotential = fun Phi y : ℝ ↦ -Phi / y := by rfl
/-- Pointwise evaluation of `zeroTFreeEnergyFromPotential`. -/
@[simp, grind =] theorem zeroTFreeEnergyFromPotential_apply (Phi y : ℝ) :
    zeroTFreeEnergyFromPotential Phi y = -Phi / y := by rfl

/-- Exact duality between `zeroTLegendreSup1RSB` and `legendreSup1RSB` at `-y`. -/
theorem zeroTLegendreSup1RSB_eq_legendreSup1RSB (sigmaE : ℝ → ℝ) (y : ℝ) :
    zeroTLegendreSup1RSB sigmaE y = legendreSup1RSB sigmaE (-y) := by
  rw [zeroTLegendreSup1RSB_apply, legendreSup1RSB_apply]; congr 1; ext E; ring

/-- Upper-bound property `sigmaE E - y * E ≤ zeroTLegendreSup1RSB sigmaE y`. -/
theorem le_zeroTLegendreSup1RSB {sigmaE : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove (Set.range fun E : ℝ ↦ sigmaE E - y * E)) (E : ℝ) :
    sigmaE E - y * E ≤ zeroTLegendreSup1RSB sigmaE y := by
  rw [zeroTLegendreSup1RSB_apply]; exact le_ciSup hbdd E

/-- Convexity of `zeroTLegendreSup1RSB sigmaE` on any convex set where the supremum is bounded. -/
theorem convexOn_zeroTLegendreSup1RSB {sigmaE : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hbdd : ∀ y ∈ s, BddAbove (Set.range fun E : ℝ ↦ sigmaE E - y * E)) :
    ConvexOn ℝ s (zeroTLegendreSup1RSB sigmaE) := by
  refine ⟨hs, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  rw [zeroTLegendreSup1RSB_apply]; refine ciSup_le fun E ↦ ?_
  have hid : sigmaE E - (a • y₁ + b • y₂) * E =
      a * (sigmaE E - y₁ * E) + b * (sigmaE E - y₂ * E) := calc
    _ = (a + b) * sigmaE E - (a * y₁ + b * y₂) * E := by
        simp only [smul_eq_mul]; rw [hab, one_mul]
    _ = _ := by ring
  rw [hid]; simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_zeroTLegendreSup1RSB (hbdd y₁ hy₁) E) ha)
    (mul_le_mul_of_nonneg_left (le_zeroTLegendreSup1RSB (hbdd y₂ hy₂) E) hb)

/-- When `zeroTLegendreSup1RSB sigmaE` attains its supremum at `E₀` and has derivative `Phi'` at
`y`, we have `Phi' = -E₀`, `Φ + y E₀ = Σ_e(E₀)`, and `complexity1RSB = Σ_e(E₀)`. -/
theorem deriv_eq_of_zeroTLegendreSup1RSB_attained {sigmaE : ℝ → ℝ} {y E₀ Phi' : ℝ}
    (hbdd : ∀ z : ℝ, BddAbove (Set.range fun E : ℝ ↦ sigmaE E - z * E))
    (hatt : zeroTLegendreSup1RSB sigmaE y = sigmaE E₀ - y * E₀)
    (hderiv : HasDerivAt (zeroTLegendreSup1RSB sigmaE) Phi' y) :
    Phi' = -E₀ ∧ zeroTLegendreSup1RSB sigmaE y + y * E₀ = sigmaE E₀ ∧
      complexity1RSB (zeroTLegendreSup1RSB sigmaE y) Phi' y = sigmaE E₀ := by
  have hfun : legendreSup1RSB sigmaE = zeroTLegendreSup1RSB sigmaE ∘ Neg.neg := by
    ext t; rw [Function.comp_apply, zeroTLegendreSup1RSB_eq_legendreSup1RSB, neg_neg]
  have hderiv_neg : HasDerivAt (legendreSup1RSB sigmaE) (-Phi') (-y) := by
    rw [hfun]; exact ((neg_neg y ▸ hderiv).comp (-y) (hasDerivAt_neg (-y))).congr_deriv (by ring)
  have hbdd' : ∀ z : ℝ, BddAbove (Set.range fun E : ℝ ↦ sigmaE E + z * E) := fun z ↦
    (show (fun E : ℝ ↦ sigmaE E + z * E) = fun E ↦ sigmaE E - (-z) * E by ext E; ring) ▸ hbdd (-z)
  have hatt' : legendreSup1RSB sigmaE (-y) = sigmaE E₀ + (-y) * E₀ := by
    rw [← zeroTLegendreSup1RSB_eq_legendreSup1RSB, hatt]; ring
  obtain ⟨h1, _⟩ := deriv_eq_of_legendreSup1RSB_attained hbdd' hatt' hderiv_neg
  have hPhi' : Phi' = -E₀ := by linarith
  have hsum : zeroTLegendreSup1RSB sigmaE y + y * E₀ = sigmaE E₀ := by rw [hatt]; ring
  refine ⟨hPhi', hsum, ?_⟩; rw [complexity1RSB_apply, hPhi']; linarith [hsum]

end ZeroTLegendre

/-! ### 2. Population-Level Zero-Temperature 1RSB Updates `(287)-(308)` -/

section PopZeroT1RSB

/-- Unnormalized Survey Propagation variable-to-factor message weight at `h ∈ spVarDomain dMax J`
for incoming message laws `q₁, ..., q_d` (`(287)`). -/
noncomputable def spPopVarUnnorm (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ}
    (q : Fin d → (ℤ → ℝ)) (h : ℤ) : ℝ :=
  if h ∈ spVarDomain dMax J then Real.exp (y * |(h : ℝ)|) * ∑ u : Fin d → ↥(spDomain J),
    (∏ a : Fin d, q a (u a).1 * Real.exp (-y * |((u a).1 : ℝ)|)) *
    if h = fVarMSInt s (fun a ↦ (u a).1) then 1 else 0 else 0
/-- Definitional unfolding of `spPopVarUnnorm`. -/
theorem spPopVarUnnorm_def (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ} (q : Fin d → (ℤ → ℝ)) :
    spPopVarUnnorm dMax J y s q = fun h ↦ if h ∈ spVarDomain dMax J then
      Real.exp (y * |(h : ℝ)|) * ∑ u : Fin d → ↥(spDomain J),
        (∏ a : Fin d, q a (u a).1 * Real.exp (-y * |((u a).1 : ℝ)|)) *
        if h = fVarMSInt s (fun a ↦ (u a).1) then 1 else 0 else 0 := by rfl
/-- Pointwise evaluation of `spPopVarUnnorm`. -/
@[simp, grind =] theorem spPopVarUnnorm_apply (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ}
    (q : Fin d → (ℤ → ℝ)) (h : ℤ) :
    spPopVarUnnorm dMax J y s q h = if h ∈ spVarDomain dMax J then
      Real.exp (y * |(h : ℝ)|) * ∑ u : Fin d → ↥(spDomain J),
        (∏ a : Fin d, q a (u a).1 * Real.exp (-y * |((u a).1 : ℝ)|)) *
        if h = fVarMSInt s (fun a ↦ (u a).1) then 1 else 0 else 0 := by rfl

/-- Normalization constant `z^{1rsb}_{i → a}` of `spPopVarUnnorm` over `spVarDomain dMax J`. -/
noncomputable def spPopVarNorm (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ} (q : Fin d → (ℤ → ℝ)) : ℝ :=
  ∑ h ∈ spVarDomain dMax J, spPopVarUnnorm dMax J y s q h
/-- Definitional unfolding of `spPopVarNorm`. -/
theorem spPopVarNorm_def (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ} :
    (spPopVarNorm dMax J y s : (Fin d → (ℤ → ℝ)) → ℝ) =
      fun q ↦ ∑ h ∈ spVarDomain dMax J, spPopVarUnnorm dMax J y s q h := by rfl
/-- Pointwise evaluation of `spPopVarNorm`. -/
@[simp, grind =] theorem spPopVarNorm_apply (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ}
    (q : Fin d → (ℤ → ℝ)) :
    spPopVarNorm dMax J y s q = ∑ h ∈ spVarDomain dMax J, spPopVarUnnorm dMax J y s q h := by rfl

/-- Normalized population-level zero-`T` 1RSB variable-to-factor operator `F_e(q₁, ..., q_d; s)`
(`(287)`, `(297)`). -/
noncomputable def spPopVarMap (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ}
    (q : Fin d → (ℤ → ℝ)) (h : ℤ) : ℝ :=
  spPopVarUnnorm dMax J y s q h / spPopVarNorm dMax J y s q
/-- Definitional unfolding of `spPopVarMap`. -/
theorem spPopVarMap_def (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ} :
    (spPopVarMap dMax J y s : (Fin d → (ℤ → ℝ)) → (ℤ → ℝ)) =
      fun q h ↦ spPopVarUnnorm dMax J y s q h / spPopVarNorm dMax J y s q := by rfl
/-- Pointwise evaluation of `spPopVarMap`. -/
@[simp, grind =] theorem spPopVarMap_apply (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ}
    (q : Fin d → (ℤ → ℝ)) (h : ℤ) :
    spPopVarMap dMax J y s q h =
      spPopVarUnnorm dMax J y s q h / spPopVarNorm dMax J y s q := by rfl

/-- Unnormalized Survey Propagation factor-to-variable message weight at `u ∈ ℤ` (`(290)`). -/
noncomputable def spPopFactorUnnorm (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) (u : ℤ) : ℝ :=
  ∑ h : Fin k → ↥(spVarDomain dMax J),
    (∏ j : Fin k, p j (h j).1) * if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0
/-- Definitional unfolding of `spPopFactorUnnorm`. -/
theorem spPopFactorUnnorm_def (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) :
    spPopFactorUnnorm dMax J p = fun u ↦ ∑ h : Fin k → ↥(spVarDomain dMax J),
      (∏ j : Fin k, p j (h j).1) * if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0 := by rfl
/-- Pointwise evaluation of `spPopFactorUnnorm`. -/
@[simp, grind =] theorem spPopFactorUnnorm_apply (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ))
    (u : ℤ) : spPopFactorUnnorm dMax J p u = ∑ h : Fin k → ↥(spVarDomain dMax J),
      (∏ j : Fin k, p j (h j).1) * if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0 := by rfl

/-- Normalization constant `\hat{z}^{1rsb}_{a → i}` of `spPopFactorUnnorm` over `spDomain J`. -/
noncomputable def spPopFactorNorm (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) : ℝ :=
  ∑ u ∈ spDomain J, spPopFactorUnnorm dMax J p u
/-- Definitional unfolding of `spPopFactorNorm`. -/
theorem spPopFactorNorm_def (dMax J : ℕ) {k : ℕ} :
    (spPopFactorNorm dMax J : (Fin k → (ℤ → ℝ)) → ℝ) =
      fun p ↦ ∑ u ∈ spDomain J, spPopFactorUnnorm dMax J p u := by rfl
/-- Pointwise evaluation of `spPopFactorNorm`. -/
@[simp, grind =] theorem spPopFactorNorm_apply (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) :
    spPopFactorNorm dMax J p = ∑ u ∈ spDomain J, spPopFactorUnnorm dMax J p u := by rfl

/-- Normalized population-level zero-`T` 1RSB factor-to-variable operator `\hat{F}_e(p₁,...,p_k)`
(`(290)`, `(299)`). -/
noncomputable def spPopFactorMap (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) (u : ℤ) : ℝ :=
  spPopFactorUnnorm dMax J p u / spPopFactorNorm dMax J p
/-- Definitional unfolding of `spPopFactorMap`. -/
theorem spPopFactorMap_def (dMax J : ℕ) {k : ℕ} :
    (spPopFactorMap dMax J : (Fin k → (ℤ → ℝ)) → (ℤ → ℝ)) =
      fun p u ↦ spPopFactorUnnorm dMax J p u / spPopFactorNorm dMax J p := by rfl
/-- Pointwise evaluation of `spPopFactorMap`. -/
@[simp, grind =] theorem spPopFactorMap_apply (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ))
    (u : ℤ) :
    spPopFactorMap dMax J p u = spPopFactorUnnorm dMax J p u / spPopFactorNorm dMax J p := by rfl

/-- Nonnegativity of `spPopVarUnnorm` when incoming message distributions are nonnegative. -/
theorem spPopVarUnnorm_nonneg (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ} {q : Fin d → (ℤ → ℝ)}
    (hq : ∀ a u, 0 ≤ q a u) (h : ℤ) : 0 ≤ spPopVarUnnorm dMax J y s q h := by
  rw [spPopVarUnnorm_apply]; split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun u _ ↦ mul_nonneg
      (Finset.prod_nonneg fun a _ ↦ mul_nonneg (hq a _) (Real.exp_pos _).le)
      (by split_ifs <;> norm_num))
  · exact le_rfl

/-- Nonnegativity of `spPopVarNorm` when incoming message distributions are nonnegative. -/
theorem spPopVarNorm_nonneg (dMax J : ℕ) (y : ℝ) (s : ℤ) {d : ℕ} {q : Fin d → (ℤ → ℝ)}
    (hq : ∀ a u, 0 ≤ q a u) : 0 ≤ spPopVarNorm dMax J y s q :=
  Finset.sum_nonneg fun h _ ↦ spPopVarUnnorm_nonneg dMax J y s hq h

/-- Strict positivity of `spPopVarNorm` whenever `d ≤ dMax - 1`, `|s| ≤ 1`, and every `q a` is
a probability distribution on `spDomain J`. -/
theorem spPopVarNorm_pos {dMax J : ℕ} (y : ℝ) {s : ℤ} (hs : |s| ≤ 1) {d : ℕ}
    (hd : d ≤ dMax - 1) {q : Fin d → (ℤ → ℝ)} (hq : ∀ a, IsIntProbOn (spDomain J) (q a)) :
    0 < spPopVarNorm dMax J y s q := by
  have hex : ∀ a : Fin d, ∃ u : ↥(spDomain J), 0 < q a u.1 := fun a ↦ by
    by_contra hnot; push Not at hnot
    linarith [Finset.sum_eq_zero fun u hu ↦ le_antisymm (hnot ⟨u, hu⟩) ((hq a).nonneg u),
      (hq a).sum_eq_one]
  choose u₀ hu₀ using hex
  let h₀ : ℤ := fVarMSInt s fun a ↦ (u₀ a).1
  have hh₀ : h₀ ∈ spVarDomain dMax J :=
    fVarMSInt_mem_spVarDomain hs (fun a ↦ (u₀ a).2) (by simpa using hd)
  have hterm : 0 < spPopVarUnnorm dMax J y s q h₀ := by
    rw [spPopVarUnnorm_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hh₀ hc]
    refine mul_pos (Real.exp_pos _) (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun u _ ↦
      mul_nonneg (Finset.prod_nonneg fun a _ ↦ mul_nonneg ((hq a).nonneg _) (Real.exp_pos _).le)
        (by split_ifs <;> norm_num)) (Finset.mem_univ u₀)))
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), mul_one]
    exact Finset.prod_pos fun a _ ↦ mul_pos (hu₀ a) (Real.exp_pos _)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun h _ ↦ spPopVarUnnorm_nonneg dMax J y s (fun a u ↦ (hq a).nonneg u) h) hh₀)

/-- `spPopVarMap` produces a probability distribution on `spVarDomain dMax J` whenever `0 < norm`.
-/
theorem isIntProbOn_spPopVarMap {dMax J : ℕ} (y : ℝ) (s : ℤ) {d : ℕ} {q : Fin d → (ℤ → ℝ)}
    (hq : ∀ a u, 0 ≤ q a u) (hpos : 0 < spPopVarNorm dMax J y s q) :
    IsIntProbOn (spVarDomain dMax J) (spPopVarMap dMax J y s q) := by
  refine (isIntProbOn_iff _ _).mpr ⟨fun h ↦ div_nonneg (spPopVarUnnorm_nonneg dMax J y s hq h)
    hpos.le, fun h hh ↦ ?_, ?_⟩
  · rw [spPopVarMap_apply, spPopVarUnnorm_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc hh,
      zero_div]
  · simp_rw [spPopVarMap_apply, ← Finset.sum_div, ← spPopVarNorm_apply]; exact div_self hpos.ne'

/-- `spPopFactorNorm` equals `1` identically on tuples of distributions on `spVarDomain dMax J`.
-/
theorem spPopFactorNorm_eq_one {dMax J k : ℕ} {p : Fin k → (ℤ → ℝ)}
    (hp : ∀ j, IsIntProbOn (spVarDomain dMax J) (p j)) : spPopFactorNorm dMax J p = 1 := by
  rw [spPopFactorNorm_apply]; simp_rw [spPopFactorUnnorm_apply]; rw [Finset.sum_comm]
  have hinner : ∀ h : Fin k → ↥(spVarDomain dMax J),
      (∑ u ∈ spDomain J, (∏ j : Fin k, p j (h j).1) *
        if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0) = ∏ j : Fin k, p j (h j).1 :=
    fun h ↦ by rw [← Finset.mul_sum, Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℝ)),
      ite_eq_left_iff.mpr (fun hc ↦ absurd (fFactorMSInt_mem_spDomain J _) hc), mul_one]
  simp_rw [hinner, ← Fintype.prod_sum (fun j (v : ↥(spVarDomain dMax J)) ↦ p j v.1)]
  exact Finset.prod_eq_one fun j _ ↦ by
    rw [Finset.sum_coe_sort (spVarDomain dMax J) (p j), (hp j).sum_eq_one]

/-- `spPopFactorMap` preserves probability support from `spVarDomain dMax J` to `spDomain J`. -/
theorem isIntProbOn_spPopFactorMap {dMax J k : ℕ} {p : Fin k → (ℤ → ℝ)}
    (hp : ∀ j, IsIntProbOn (spVarDomain dMax J) (p j)) :
    IsIntProbOn (spDomain J) (spPopFactorMap dMax J p) := by
  have h1 := spPopFactorNorm_eq_one hp
  refine (isIntProbOn_iff _ _).mpr ⟨fun u ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [spPopFactorMap_apply, h1, div_one, spPopFactorUnnorm_apply]
    exact Finset.sum_nonneg fun h _ ↦ mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hp j).nonneg _)
      (by split_ifs <;> norm_num)
  · rw [spPopFactorMap_apply, h1, div_one, spPopFactorUnnorm_apply]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    have hne : u ≠ fFactorMSInt J (fun j ↦ (h j).1) :=
      fun heq ↦ hu (heq ▸ fFactorMSInt_mem_spDomain J _)
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, mul_zero]
  · simp_rw [spPopFactorMap_apply, ← Finset.sum_div, ← spPopFactorNorm_apply, h1, div_one]

/-- Measurability of `spPopVarUnnorm dMax J y s · h`. -/
theorem measurable_spPopVarUnnorm (dMax J : ℕ) (y : ℝ) (s : ℤ) (d : ℕ) (h : ℤ) :
    Measurable fun q : Fin d → (ℤ → ℝ) ↦ spPopVarUnnorm dMax J y s q h := by
  simp_rw [spPopVarUnnorm_apply]; by_cases hh : h ∈ spVarDomain dMax J
  · simp only [hh, ↓reduceIte]
    exact (Finset.measurable_fun_sum _ fun u _ ↦ (Finset.measurable_fun_prod _ fun a _ ↦
      ((measurable_pi_apply (u a).1).comp (measurable_pi_apply a)).mul_const _).mul_const _)
      |>.const_mul _
  · simp only [hh, ↓reduceIte]; exact measurable_const

/-- Measurability of `spPopVarNorm dMax J y s`. -/
theorem measurable_spPopVarNorm (dMax J : ℕ) (y : ℝ) (s : ℤ) (d : ℕ) :
    Measurable (spPopVarNorm dMax J y s : (Fin d → (ℤ → ℝ)) → ℝ) :=
  (Finset.measurable_fun_sum _ fun h _ ↦ measurable_spPopVarUnnorm dMax J y s d h : _)

/-- Measurability of `spPopVarMap dMax J y s`. -/
theorem measurable_spPopVarMap (dMax J : ℕ) (y : ℝ) (s : ℤ) (d : ℕ) :
    Measurable (spPopVarMap dMax J y s : (Fin d → (ℤ → ℝ)) → (ℤ → ℝ)) :=
  measurable_pi_iff.mpr fun h ↦
    (measurable_spPopVarUnnorm dMax J y s d h).div (measurable_spPopVarNorm dMax J y s d)

/-- Measurability of `spPopFactorUnnorm dMax J · u`. -/
theorem measurable_spPopFactorUnnorm (dMax J k : ℕ) (u : ℤ) :
    Measurable fun p : Fin k → (ℤ → ℝ) ↦ spPopFactorUnnorm dMax J p u :=
  (Finset.measurable_fun_sum _ fun h _ ↦ (Finset.measurable_fun_prod _ fun j _ ↦
    (measurable_pi_apply (h j).1).comp (measurable_pi_apply j)).mul_const _ : _)

/-- Measurability of `spPopFactorNorm dMax J`. -/
theorem measurable_spPopFactorNorm (dMax J k : ℕ) :
    Measurable (spPopFactorNorm dMax J : (Fin k → (ℤ → ℝ)) → ℝ) :=
  (Finset.measurable_fun_sum _ fun u _ ↦ measurable_spPopFactorUnnorm dMax J k u : _)

/-- Measurability of `spPopFactorMap dMax J`. -/
theorem measurable_spPopFactorMap (dMax J k : ℕ) :
    Measurable (spPopFactorMap dMax J : (Fin k → (ℤ → ℝ)) → (ℤ → ℝ)) :=
  measurable_pi_iff.mpr fun u ↦
    (measurable_spPopFactorUnnorm dMax J k u).div (measurable_spPopFactorNorm dMax J k)

/-- On Dirac atom tuples `fun a w ↦ 1_{w = (u₀ a).1}`, `spPopVarMap` collapses to the Dirac atom
at `fVarMSInt s (fun a ↦ (u₀ a).1)` whenever `d ≤ dMax - 1` and `|s| ≤ 1`. -/
theorem spPopVarMap_dirac {dMax J : ℕ} (y : ℝ) {s : ℤ} (hs : |s| ≤ 1) {d : ℕ}
    (hd : d ≤ dMax - 1) (u₀ : Fin d → ↥(spDomain J)) :
    spPopVarMap dMax J y s (fun a w ↦ if w = (u₀ a).1 then (1 : ℝ) else 0) =
      fun w ↦ if w = fVarMSInt s (fun a ↦ (u₀ a).1) then 1 else 0 := by
  let h₀ := fVarMSInt s fun a ↦ (u₀ a).1
  have hh₀ : h₀ ∈ spVarDomain dMax J :=
    fVarMSInt_mem_spVarDomain hs (fun a ↦ (u₀ a).2) (by simpa using hd)
  let c : ℝ := Real.exp (y * |(h₀ : ℝ)|) * ∏ a : Fin d, Real.exp (-y * |((u₀ a).1 : ℝ)|)
  have hunnorm : ∀ w : ℤ,
      spPopVarUnnorm dMax J y s (fun a v ↦ if v = (u₀ a).1 then (1 : ℝ) else 0) w =
        if w = h₀ then c else 0 := fun w ↦ by
    have hsum : (∑ u : Fin d → ↥(spDomain J), (∏ a : Fin d, (if (u a).1 = (u₀ a).1 then (1 : ℝ)
        else 0) * Real.exp (-y * |((u a).1 : ℝ)|)) *
        if w = fVarMSInt s (fun a ↦ (u a).1) then 1 else 0) =
        (∏ a : Fin d, Real.exp (-y * |((u₀ a).1 : ℝ)|)) * if w = h₀ then 1 else 0 := by
      simp_rw [Finset.prod_mul_distrib, prod_ite_subtype_eq_one u₀]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
    rw [spPopVarUnnorm_apply]; split_ifs with hw1 hw2 hw3
    · rw [hsum, hw2, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, mul_one]
    · rw [hsum, ite_eq_right_iff.mpr fun hc ↦ absurd hc hw2, mul_zero, mul_zero]
    · exact absurd (hw3 ▸ hh₀) hw1
    · rfl
  have hnorm : spPopVarNorm dMax J y s (fun a v ↦ if v = (u₀ a).1 then (1 : ℝ) else 0) = c := by
    rw [spPopVarNorm_apply]; simp_rw [hunnorm]; simp [hh₀]
  have hcpos : 0 < c := mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
  ext w; rw [spPopVarMap_apply, hunnorm w, hnorm]; split_ifs
  · exact div_self hcpos.ne'
  · exact zero_div _

/-- On Dirac atom tuples `fun j w ↦ 1_{w = (h₀ j).1}`, `spPopFactorMap` collapses to the Dirac
atom at `fFactorMSInt J (fun j ↦ (h₀ j).1)`. -/
theorem spPopFactorMap_dirac {dMax J k : ℕ} (h₀ : Fin k → ↥(spVarDomain dMax J)) :
    spPopFactorMap dMax J (fun j w ↦ if w = (h₀ j).1 then (1 : ℝ) else 0) =
      fun w ↦ if w = fFactorMSInt J (fun j ↦ (h₀ j).1) then 1 else 0 := by
  let u₀ := fFactorMSInt J fun j ↦ (h₀ j).1
  have hu₀ : u₀ ∈ spDomain J := fFactorMSInt_mem_spDomain J _
  have hunnorm : ∀ w : ℤ,
      spPopFactorUnnorm dMax J (fun j v ↦ if v = (h₀ j).1 then (1 : ℝ) else 0) w =
        if w = u₀ then 1 else 0 := fun w ↦ by
    rw [spPopFactorUnnorm_apply]
    simp only [prod_ite_subtype_eq_one h₀, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; rfl
  have hnorm : spPopFactorNorm dMax J (fun j v ↦ if v = (h₀ j).1 then (1 : ℝ) else 0) = 1 := by
    rw [spPopFactorNorm_apply]; simp_rw [hunnorm]; simp [hu₀]
  ext w; rw [spPopFactorMap_apply, hunnorm w, hnorm, div_one]

/-- Population-level zero-`T` 1RSB variable update `\mathcal{P}_e^{1rsb}` (`(297)`). -/
noncomputable def zeroT1RSBPopVarUpdate (lam : ℕ → ℝ) (dMax J : ℕ) (y : ℝ)
    (cQ : Measure (ℤ → ℝ)) : Measure (ℤ → ℝ) :=
  ∑ d ∈ Finset.range dMax, ENNReal.ofReal (excessDegreeResidual lam dMax d) •
    (ENNReal.ofReal (1 / 2) • ∑ sIdx : ZMod 2,
      Measure.map (spPopVarMap dMax J y (spinOfBitInt sIdx)) (Measure.pi fun _ : Fin d ↦ cQ))
/-- Definitional unfolding of `zeroT1RSBPopVarUpdate`. -/
theorem zeroT1RSBPopVarUpdate_def (lam : ℕ → ℝ) (dMax J : ℕ) (y : ℝ) :
    zeroT1RSBPopVarUpdate lam dMax J y = fun cQ ↦ ∑ d ∈ Finset.range dMax,
      ENNReal.ofReal (excessDegreeResidual lam dMax d) • (ENNReal.ofReal (1 / 2) •
        ∑ sIdx : ZMod 2, Measure.map (spPopVarMap dMax J y (spinOfBitInt sIdx))
          (Measure.pi fun _ : Fin d ↦ cQ)) := by rfl
/-- Pointwise evaluation of `zeroT1RSBPopVarUpdate`. -/
@[simp, grind =] theorem zeroT1RSBPopVarUpdate_apply (lam : ℕ → ℝ) (dMax J : ℕ) (y : ℝ)
    (cQ : Measure (ℤ → ℝ)) :
    zeroT1RSBPopVarUpdate lam dMax J y cQ = ∑ d ∈ Finset.range dMax,
      ENNReal.ofReal (excessDegreeResidual lam dMax d) • (ENNReal.ofReal (1 / 2) •
        ∑ sIdx : ZMod 2, Measure.map (spPopVarMap dMax J y (spinOfBitInt sIdx))
          (Measure.pi fun _ : Fin d ↦ cQ)) := by rfl

/-- Population-level zero-`T` 1RSB factor update `\mathcal{Q}_e^{1rsb}` (`(299)`). -/
noncomputable def zeroT1RSBPopFactorUpdate (pDeg : ℕ → ℝ) (kMax dMax J : ℕ)
    (cP : Measure (ℤ → ℝ)) : Measure (ℤ → ℝ) :=
  ∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual pDeg kMax k) •
    Measure.map (spPopFactorMap dMax J) (Measure.pi fun _ : Fin k ↦ cP)
/-- Definitional unfolding of `zeroT1RSBPopFactorUpdate`. -/
theorem zeroT1RSBPopFactorUpdate_def (pDeg : ℕ → ℝ) (kMax dMax J : ℕ) :
    zeroT1RSBPopFactorUpdate pDeg kMax dMax J = fun cP ↦ ∑ k ∈ Finset.range kMax,
      ENNReal.ofReal (excessDegreeResidual pDeg kMax k) •
        Measure.map (spPopFactorMap dMax J) (Measure.pi fun _ : Fin k ↦ cP) := by rfl
/-- Pointwise evaluation of `zeroT1RSBPopFactorUpdate`. -/
@[simp, grind =] theorem zeroT1RSBPopFactorUpdate_apply (pDeg : ℕ → ℝ) (kMax dMax J : ℕ)
    (cP : Measure (ℤ → ℝ)) :
    zeroT1RSBPopFactorUpdate pDeg kMax dMax J cP = ∑ k ∈ Finset.range kMax,
      ENNReal.ofReal (excessDegreeResidual pDeg kMax k) •
        Measure.map (spPopFactorMap dMax J) (Measure.pi fun _ : Fin k ↦ cP) := by rfl

/-- Population-level zero-`T` 1RSB fixed-point equations `(295)-(300)`. -/
def IsPopZeroT1RSBFixedPoint (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    (cP cQ : Measure (ℤ → ℝ)) : Prop :=
  cP = zeroT1RSBPopVarUpdate lam dMax J y cQ ∧ cQ = zeroT1RSBPopFactorUpdate pDeg kMax dMax J cP
/-- Definitional unfolding of `IsPopZeroT1RSBFixedPoint`. -/
theorem isPopZeroT1RSBFixedPoint_def (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    (cP cQ : Measure (ℤ → ℝ)) :
    IsPopZeroT1RSBFixedPoint lam pDeg dMax kMax J y cP cQ =
      (cP = zeroT1RSBPopVarUpdate lam dMax J y cQ ∧
        cQ = zeroT1RSBPopFactorUpdate pDeg kMax dMax J cP) := by rfl
/-- Characterization of `IsPopZeroT1RSBFixedPoint`. -/
@[simp, grind =] theorem isPopZeroT1RSBFixedPoint_iff (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    (cP cQ : Measure (ℤ → ℝ)) :
    IsPopZeroT1RSBFixedPoint lam pDeg dMax kMax J y cP cQ ↔
      cP = zeroT1RSBPopVarUpdate lam dMax J y cQ ∧
        cQ = zeroT1RSBPopFactorUpdate pDeg kMax dMax J cP := by rfl

/-- Trivial RS Dirac lift `∑ z ∈ S, p(z) δ[· - δ(· - z)]` (`(307)-(308)`). -/
noncomputable def zeroTDiracLift (S : Finset ℤ) (p : ℤ → ℝ) : Measure (ℤ → ℝ) :=
  ∑ z ∈ S, ENNReal.ofReal (p z) • Measure.dirac fun w ↦ if w = z then (1 : ℝ) else 0
/-- Definitional unfolding of `zeroTDiracLift`. -/
theorem zeroTDiracLift_def (S : Finset ℤ) :
    zeroTDiracLift S = fun p ↦ ∑ z ∈ S, ENNReal.ofReal (p z) •
      Measure.dirac fun w ↦ if w = z then (1 : ℝ) else 0 := by rfl
/-- Pointwise evaluation of `zeroTDiracLift`. -/
@[simp, grind =] theorem zeroTDiracLift_apply (S : Finset ℤ) (p : ℤ → ℝ) :
    zeroTDiracLift S p = ∑ z ∈ S, ENNReal.ofReal (p z) •
      Measure.dirac fun w ↦ if w = z then (1 : ℝ) else 0 := by rfl

/-- `zeroTDiracLift S p` is a probability measure whenever `IsIntProbOn S p`. -/
theorem isProbabilityMeasure_zeroTDiracLift {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p) :
    IsProbabilityMeasure (zeroTDiracLift S p) := by
  refine ⟨?_⟩; rw [zeroTDiracLift_apply, measure_coe_finset_sum]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hp.nonneg z), hp.sum_eq_one, ENNReal.ofReal_one]

/-- `zeroTDiracLift S p` is a.e.-supported on `IsIntProbOn S`. -/
theorem ae_isIntProbOn_zeroTDiracLift (S : Finset ℤ) (p : ℤ → ℝ) :
    ∀ᵐ f ∂(zeroTDiracLift S p), IsIntProbOn S f := by
  rw [ae_iff, zeroTDiracLift_apply, measure_coe_finset_sum]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hprob : IsIntProbOn S fun w ↦ if w = z then (1 : ℝ) else 0 :=
    (isIntProbOn_iff _ _).mpr ⟨fun w ↦ by split_ifs <;> norm_num,
      fun w hw ↦ ite_eq_right_iff.mpr fun hweq ↦ absurd (hweq ▸ hz) hw, by
      rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℝ)), ite_eq_left_iff.mpr fun hc ↦ absurd hz hc]⟩
  have hmeas : MeasurableSet {a : ℤ → ℝ | ¬IsIntProbOn S a} := (measurableSet_isIntProbOn S).compl
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas,
    Set.indicator_of_notMem (by simpa using hprob), mul_zero]

private lemma measure_pi_zeroTDiracLift {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p)
    (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ zeroTDiracLift S p) =
      ∑ v : Fin n → ↥S, ENNReal.ofReal (∏ i : Fin n, p (v i).1) •
        Measure.dirac (fun i w ↦ if w = (v i).1 then (1 : ℝ) else 0) := by
  classical
  have := isProbabilityMeasure_zeroTDiracLift hp
  refine Measure.pi_eq fun s hs ↦ ?_; rw [measure_coe_finset_sum]
  have hrow : ∀ i : Fin n, zeroTDiracLift S p (s i) = ∑ z : ↥S, ENNReal.ofReal (p z.1) *
      (s i).indicator 1 (fun w ↦ if w = z.1 then 1 else 0) := fun i ↦ by
    rw [zeroTDiracLift_apply, measure_coe_finset_sum, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hs i)]
  rw [show (∏ i : Fin n, zeroTDiracLift S p (s i)) = ∑ v : Fin n → ↥S,
      ∏ i : Fin n, ENNReal.ofReal (p (v i).1) *
        (s i).indicator 1 (fun w ↦ if w = (v i).1 then 1 else 0) from by
      simp_rw [hrow]; exact Fintype.prod_sum _]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
    Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hp.nonneg (v i).1)]
  congr 1; by_cases hv : (fun i w ↦ if w = (v i).1 then (1 : ℝ) else 0) ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem hv, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (hv i (Set.mem_univ i)), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem hv]; obtain ⟨i₀, hi₀⟩ := not_forall.mp (Set.mem_univ_pi.not.mp hv)
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ 1)).symm

private lemma prod_zeroTDiracLift {S T : Finset ℤ} {p q : ℤ → ℝ} (hp : IsIntProbOn S p)
    (hq : IsIntProbOn T q) :
    (zeroTDiracLift S p).prod (zeroTDiracLift T q) =
      ∑ z ∈ S, ∑ w ∈ T, ENNReal.ofReal (p z * q w) •
        Measure.dirac ((fun a ↦ if a = z then (1 : ℝ) else 0),
          (fun b ↦ if b = w then (1 : ℝ) else 0)) := by
  classical
  have := isProbabilityMeasure_zeroTDiracLift hp; have := isProbabilityMeasure_zeroTDiracLift hq
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  have heval : ∀ (U : Finset ℤ) (r : ℤ → ℝ) (C : Set (ℤ → ℝ)), MeasurableSet C →
      zeroTDiracLift U r C = ∑ z ∈ U, ENNReal.ofReal (r z) *
        C.indicator 1 (fun a ↦ if a = z then 1 else 0) := fun U r C hC ↦ by
    rw [zeroTDiracLift_apply, measure_coe_finset_sum]
    exact Finset.sum_congr rfl fun z _ ↦
      by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hC]
  rw [measure_coe_finset_sum]
  simp_rw [measure_coe_finset_sum, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hA.prod hB)]
  rw [heval S p A hA, heval T q B hB, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [ENNReal.ofReal_mul (hp.nonneg z)]
  by_cases hz : (fun a ↦ if a = z then (1 : ℝ) else 0) ∈ A <;>
    by_cases hw : (fun b ↦ if b = w then (1 : ℝ) else 0) ∈ B <;> simp [hz, hw]

private lemma map_fin_pi_zeroTDiracLift {S T : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p)
    (n : ℕ) {g : (Fin n → (ℤ → ℝ)) → (ℤ → ℝ)} (hg : Measurable g)
    {f : (Fin n → ↥S) → ℤ} (hf : ∀ v, f v ∈ T)
    (hdir : ∀ v, g (fun i w ↦ if w = (v i).1 then (1 : ℝ) else 0) =
      fun w ↦ if w = f v then 1 else 0) :
    Measure.map g (Measure.pi fun _ : Fin n ↦ zeroTDiracLift S p) =
      ∑ z ∈ T, ENNReal.ofReal (∑ v : Fin n → ↥S, (∏ i : Fin n, p (v i).1) *
        if z = f v then 1 else 0) • Measure.dirac (fun w ↦ if w = z then (1 : ℝ) else 0) := by
  rw [measure_pi_zeroTDiracLift hp n, map_finsetSum_smul_dirac _ _ _ hg]
  have hstep : ∀ v : Fin n → ↥S, ENNReal.ofReal (∏ i : Fin n, p (v i).1) •
      Measure.dirac (g fun i w ↦ if w = (v i).1 then 1 else 0) =
      ∑ z ∈ T, ENNReal.ofReal ((∏ i : Fin n, p (v i).1) * if z = f v then 1 else 0) •
        Measure.dirac (fun w ↦ if w = z then (1 : ℝ) else 0) := fun v ↦ by
    rw [hdir v, Finset.sum_eq_single (f v) (fun z _ hne ↦ by
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, mul_zero, ENNReal.ofReal_zero, zero_smul])
      fun hc ↦ absurd (hf v) hc]
    simp
  simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun v _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hp.nonneg _) (by split_ifs <;> norm_num)]

/-- Bochner integral against the `n`-fold product of a `zeroTDiracLift` measure. -/
theorem integral_pi_zeroTDiracLift {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p)
    (n : ℕ) {f : (Fin n → (ℤ → ℝ)) → ℝ} (hf : Measurable f) :
    (∫ v, f v ∂(Measure.pi fun _ : Fin n ↦ zeroTDiracLift S p)) =
      ∑ v : Fin n → ↥S, (∏ i : Fin n, p (v i).1) *
        f (fun i w ↦ if w = (v i).1 then 1 else 0) := by
  rw [measure_pi_zeroTDiracLift hp n, integral_finsetSum_ofReal_dirac _ _
    (fun v _ ↦ Finset.prod_nonneg fun i _ ↦ hp.nonneg _) _ hf]

/-- Bochner integral against the product of two `zeroTDiracLift` measures. -/
theorem integral_prod_zeroTDiracLift {S T : Finset ℤ} {p q : ℤ → ℝ}
    (hp : IsIntProbOn S p) (hq : IsIntProbOn T q) {f : (ℤ → ℝ) × (ℤ → ℝ) → ℝ}
    (hf : Measurable f) :
    (∫ pq, f pq ∂((zeroTDiracLift S p).prod (zeroTDiracLift T q))) =
      ∑ h ∈ S, ∑ u ∈ T, p h * q u *
        f (fun a ↦ if a = h then 1 else 0, fun b ↦ if b = u then 1 else 0) := by
  rw [prod_zeroTDiracLift hp hq, ← Finset.sum_product', integral_finsetSum_ofReal_dirac _ _
    (fun _ _ ↦ mul_nonneg (hp.nonneg _) (hq.nonneg _)) _ hf, Finset.sum_product]

/-- Trivial RS Dirac lift theorem `(307)-(308)`: any bounded zero-`T` RS fixed point `(p, q)`
embeds as `(zeroTDiracLift (spVarDomain dMax J) p, zeroTDiracLift (spDomain J) q)` solving
`IsPopZeroT1RSBFixedPoint` for every Parisi parameter `y : ℝ`. -/
theorem isPopZeroT1RSBFixedPoint_diracLift {lam pDeg : ℕ → ℝ} {dMax kMax J : ℕ} {p q : ℤ → ℝ}
    (hlam_nn : ∀ d ∈ Finset.Icc 1 dMax, 0 ≤ lam d)
    (hp_nn : ∀ k ∈ Finset.Icc 1 kMax, 0 ≤ pDeg k)
    (hp : IsIntProbOn (spVarDomain dMax J) p) (hq : IsIntProbOn (spDomain J) q)
    (hrs : IsZeroTRSFixedPoint dMax kMax J lam pDeg p q) (y : ℝ) :
    IsPopZeroT1RSBFixedPoint lam pDeg dMax kMax J y
      (zeroTDiracLift (spVarDomain dMax J) p) (zeroTDiracLift (spDomain J) q) := by
  obtain ⟨hrsP, hrsQ⟩ := (isZeroTRSFixedPoint_iff _ _ _ _ _ _ _).mp hrs
  rw [isPopZeroT1RSBFixedPoint_iff]; refine ⟨?_, ?_⟩
  · rw [zeroT1RSBPopVarUpdate_apply]
    let termV (d : ℕ) (sIdx : ZMod 2) (h : ℤ) : ℝ := ∑ u : Fin d → ↥(spDomain J),
      (∏ a : Fin d, q (u a).1) * if h = fVarMSInt (spinOfBitInt sIdx) (fun a ↦ (u a).1)
        then 1 else 0
    have htermV_nn : ∀ d sIdx h, 0 ≤ termV d sIdx h := fun d sIdx h ↦ Finset.sum_nonneg
      fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hq.nonneg _) (by split_ifs <;> norm_num)
    have hterm : ∀ d ∈ Finset.range dMax, ENNReal.ofReal (excessDegreeResidual lam dMax d) •
          (ENNReal.ofReal (1 / 2) • ∑ sIdx : ZMod 2,
            Measure.map (spPopVarMap dMax J y (spinOfBitInt sIdx))
              (Measure.pi fun _ : Fin d ↦ zeroTDiracLift (spDomain J) q)) =
        ∑ h ∈ spVarDomain dMax J,
          ENNReal.ofReal (excessDegreeResidual lam dMax d * (1 / 2) * ∑ sIdx : ZMod 2,
            termV d sIdx h) • Measure.dirac (fun w ↦ if w = h then (1 : ℝ) else 0) :=
      fun d hd ↦ by
        have hd_le : d ≤ dMax - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hd)
        simp_rw [show ∀ sIdx : ZMod 2, Measure.map (spPopVarMap dMax J y (spinOfBitInt sIdx))
              (Measure.pi fun _ : Fin d ↦ zeroTDiracLift (spDomain J) q) =
            ∑ h ∈ spVarDomain dMax J, ENNReal.ofReal (termV d sIdx h) •
              Measure.dirac (fun w ↦ if w = h then (1 : ℝ) else 0) from fun sIdx ↦
          map_fin_pi_zeroTDiracLift hq d (measurable_spPopVarMap dMax J y (spinOfBitInt sIdx) d)
            (fun u ↦ fVarMSInt_mem_spVarDomain (abs_spinOfBitInt_le_one sIdx) (fun a ↦ (u a).2)
              (by simpa using hd_le))
            (fun u ↦ spPopVarMap_dirac y (abs_spinOfBitInt_le_one sIdx) hd_le u)]
        rw [Finset.sum_comm, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [← Finset.sum_smul, smul_smul, smul_smul,
          ← ENNReal.ofReal_sum_of_nonneg (fun sIdx _ ↦ htermV_nn d sIdx h), mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_mul (excessDegreeResidual_nonneg hlam_nn d), ← mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, zeroTDiracLift_apply]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun d _ ↦ mul_nonneg (mul_nonneg
      (excessDegreeResidual_nonneg hlam_nn d) (by norm_num))
      (Finset.sum_nonneg fun sIdx _ ↦ htermV_nn d sIdx h)]
    simp_rw [hrsP h, zeroTRSVarMap_apply]; rfl
  · rw [zeroT1RSBPopFactorUpdate_apply]
    have hterm : ∀ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual pDeg kMax k) •
          Measure.map (spPopFactorMap dMax J)
            (Measure.pi fun _ : Fin k ↦ zeroTDiracLift (spVarDomain dMax J) p) =
        ∑ u ∈ spDomain J, ENNReal.ofReal (excessDegreeResidual pDeg kMax k *
          ∑ h : Fin k → ↥(spVarDomain dMax J), (∏ j : Fin k, p (h j).1) *
            if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0) •
          Measure.dirac (fun w ↦ if w = u then (1 : ℝ) else 0) := fun k _ ↦ by
      rw [map_fin_pi_zeroTDiracLift hp k (measurable_spPopFactorMap dMax J k)
        (fun h ↦ fFactorMSInt_mem_spDomain J (fun j ↦ (h j).1)) (fun h ↦ spPopFactorMap_dirac h),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun u _ ↦
        by rw [smul_smul, ← ENNReal.ofReal_mul (excessDegreeResidual_nonneg hp_nn k)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, zeroTDiracLift_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg
      (excessDegreeResidual_nonneg hp_nn k) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ hp.nonneg _) (by split_ifs <;> norm_num))]
    simp_rw [hrsQ u, zeroTRSFactorMap_apply]

/-- Non-vacuity witness: the Dirac lift of `(witnessPZeroT, witnessQZeroT)` solves
`IsPopZeroT1RSBFixedPoint` on the `(2, 2)`-regular ensemble at `J = 1` for every `y : ℝ`. -/
theorem isPopZeroT1RSBFixedPoint_witnessZeroT (y : ℝ) :
    IsPopZeroT1RSBFixedPoint reg22Profile reg22Profile 2 2 1 y
      (zeroTDiracLift (spVarDomain 2 1) witnessPZeroT)
      (zeroTDiracLift (spDomain 1) witnessQZeroT) := by
  have hreg : ∀ i ∈ Finset.Icc 1 2, 0 ≤ reg22Profile i := fun i _ ↦ by
    rw [reg22Profile_apply]; split_ifs <;> norm_num
  exact isPopZeroT1RSBFixedPoint_diracLift hreg hreg isIntProbOn_witnessPZeroT
    isIntProbOn_witnessQZeroT isZeroTRSFixedPoint_witnessZeroT y

end PopZeroT1RSB

end Papers.arxiv_2207_00504
