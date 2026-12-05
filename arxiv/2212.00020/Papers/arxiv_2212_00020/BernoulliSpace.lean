module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "Abstract Model of Continuous-Time
   Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer", arXiv:2212.00020
   (v1), https://arxiv.org/abs/2212.00020. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Bernoulli Space and Canonical Orthonormal Basis

This module formalizes the finite-subset index notation and the Bernoulli space
`(\Omega, \mathscr{F}, P)` together with the space `\mathfrak{h} = L^2(\Omega, \mathscr{F}, P)`
of square-integrable complex-valued Bernoulli functionals and its canonical Walsh orthonormal
basis `\{Z_\sigma \mid \sigma \in \Gamma\}` from Sections 1 and 2 of Ce Wang's
*Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and Perfect State
Transfer* (`arXiv:2212.00020v1`).

## Main declarations

- `Gamma`, `natPrefix`, `GammaL`: the finite power set `\Gamma` of `\mathbb{N}`, the initial
  segment `\mathbb{N}_L = \{0, \dots, L\}`, and its power set `\Gamma_L`, with membership,
  cardinality (`2^{L+1}`), and Boolean operation lemmas.
- `Spin`, `BernoulliSpace`, `uncountable_bernoulliSpace`, `coordProj`, `bernoulliSigma`,
  `bernoulliSigma_eq_pi`: the two-point spin space `\{-1, 1\}`, the uncountable configuration
  space `\Omega = \mathbb{N} \to \{-1, 1\}`, canonical projections `\zeta_n`, and equivalence
  between `\sigma(\zeta_n ; n \ge 0)` and the product `\sigma`-algebra.
- `spinMeasure`, `spinMeasure_eq_bernoulliMeasure`, `spinBoolEquiv`,
  `bernoulliSpaceMeasurableEquiv`, `measurePreserving_bernoulliSpaceMeasurableEquiv`: canonical
  bridges identifying `spinMeasure` with `ProbabilityTheory.bernoulliMeasure` and
  `bernoulliMeasure` with `ProbabilityTheory.bernoulliProdMeasure` on
  `\mathbb{N} \to \mathrm{Bool}`.
- `bernoulliMeasure`, `bernoulliMeasure_cylinder`, `existsUnique_bernoulliMeasure`,
  `bernoulliMeasure_map_tuple`, `existsUnique_bernoulliMeasure_tuple`: the product Bernoulli measure
  `P` for parameter sequence `(\theta_n)_{n \ge 0}` with `0 < \theta_n < 1`, its cylinder and
  `k`-tuple pushforward formulas (Equation `(2.2)`), and Kolmogorov existence/uniqueness.
- `BernoulliL2`, `bernoulliL2_inner_eq`, `stdSpinFun`, `walshFun`, `walshL2`, `inner_walshL2`,
  `orthonormal_walshL2`, `orthogonal_span_walshL2_eq_bot`, `canonicalBasis`,
  `not_finiteDimensional_bernoulliL2`: the Hilbert space
  `\mathfrak{h} = L^2(\Omega, \mathscr{F}, P)`, standardized projections `Z_n`, Walsh functionals
  `Z_\sigma`, orthonormality, completeness via `\pi`-\lambda` cylinder expansion, the resulting
  `HilbertBasis`, and infinite-dimensionality.

## Source correspondence

- `arXiv:2212.00020v1`, Abstract: `not_finiteDimensional_bernoulliL2`.
- `arXiv:2212.00020v1`, Section 1 (Equations `(1.1)`–`(1.2)`): `Gamma`, `natPrefix`, `GammaL`.
- `arXiv:2212.00020v1`, Section 2 (Equations `(2.1)`–`(2.5)`): `BernoulliSpace`,
  `uncountable_bernoulliSpace`, `coordProj`, `bernoulliSigma`, `spinMeasure_eq_bernoulliMeasure`,
  `bernoulliSpaceMeasurableEquiv`, `measurePreserving_bernoulliSpaceMeasurableEquiv`,
  `bernoulliMeasure`, `bernoulliMeasure_map_tuple`, `existsUnique_bernoulliMeasure_tuple`,
  `existsUnique_bernoulliMeasure`, `BernoulliL2`, `stdSpinFun`, `walshFun`, `canonicalBasis`.

## Formalization Notes

None in Sections 1 and 2.
-/

@[expose] public section

namespace Papers.arxiv_2212_00020

open scoped Papers.arxiv_2212_00020
open MeasureTheory ProbabilityTheory
open scoped symmDiff

/-! ### Section 1: Finite Subset Index Notation -/

/-- The collection `\Gamma` of all finite subsets of `\mathbb{N}`. -/
abbrev Gamma : Type := Finset ℕ

/-- The initial segment `\mathbb{N}_L = \{0, 1, \dots, L\}` of `\mathbb{N}`. -/
def natPrefix (L : ℕ) : Finset ℕ := Finset.range (L + 1)

/-- The finite power set `\Gamma_L` of `\mathbb{N}_L`. -/
def GammaL (L : ℕ) : Finset Gamma := (natPrefix L).powerset

theorem natPrefix_def (L : ℕ) : natPrefix L = Finset.range (L + 1) := rfl

theorem GammaL_def (L : ℕ) : GammaL L = (natPrefix L).powerset := rfl

@[simp]
theorem mem_natPrefix_iff (L n : ℕ) : n ∈ natPrefix L ↔ n ≤ L := by
  simp [natPrefix]

@[simp]
theorem card_natPrefix (L : ℕ) : (natPrefix L).card = L + 1 := by
  simp [natPrefix]

@[simp]
theorem mem_GammaL_iff (L : ℕ) (σ : Gamma) : σ ∈ GammaL L ↔ σ ⊆ natPrefix L := by
  simp [GammaL]

theorem mem_GammaL_iff_forall_le (L : ℕ) (σ : Gamma) : σ ∈ GammaL L ↔ ∀ k ∈ σ, k ≤ L := by
  simp [GammaL, Finset.subset_iff]

@[simp]
theorem card_GammaL (L : ℕ) : (GammaL L).card = 2 ^ (L + 1) := by
  simp [GammaL]

theorem empty_mem_GammaL (L : ℕ) : (∅ : Gamma) ∈ GammaL L := by
  simp [GammaL]

theorem natPrefix_mem_GammaL (L : ℕ) : natPrefix L ∈ GammaL L := by
  simp [GammaL]

theorem sdiff_mem_GammaL {L : ℕ} {σ τ : Gamma} (hσ : σ ∈ GammaL L) : σ \ τ ∈ GammaL L := by
  rw [mem_GammaL_iff] at hσ ⊢
  exact Finset.sdiff_subset.trans hσ

theorem symmDiff_mem_GammaL {L : ℕ} {σ τ : Gamma} (hσ : σ ∈ GammaL L) (hτ : τ ∈ GammaL L) :
    σ ∆ τ ∈ GammaL L := by
  rw [mem_GammaL_iff] at hσ hτ ⊢
  exact Finset.symmDiff_subset_union.trans (Finset.union_subset hσ hτ)

theorem inter_mem_GammaL {L : ℕ} {σ τ : Gamma} (hσ : σ ∈ GammaL L) : σ ∩ τ ∈ GammaL L := by
  rw [mem_GammaL_iff] at hσ ⊢
  exact Finset.inter_subset_left.trans hσ

theorem union_mem_GammaL {L : ℕ} {σ τ : Gamma} (hσ : σ ∈ GammaL L) (hτ : τ ∈ GammaL L) :
    σ ∪ τ ∈ GammaL L := by
  rw [mem_GammaL_iff] at hσ hτ ⊢
  exact Finset.union_subset hσ hτ

theorem insert_mem_GammaL {L k : ℕ} {σ : Gamma} (hk : k ≤ L) (hσ : σ ∈ GammaL L) :
    insert k σ ∈ GammaL L := by
  rw [mem_GammaL_iff] at hσ ⊢
  exact Finset.insert_subset ((mem_natPrefix_iff L k).mpr hk) hσ

theorem erase_mem_GammaL {L k : ℕ} {σ : Gamma} (hσ : σ ∈ GammaL L) :
    σ.erase k ∈ GammaL L := by
  rw [mem_GammaL_iff] at hσ ⊢
  exact (Finset.erase_subset k σ).trans hσ

/-! ### Section 2: Spin Space, Bernoulli Space, and Product Measure -/

/-- The two-point spin state space `\{-1, 1\} \subset \mathbb{R}`. -/
abbrev Spin : Type := ({-1, 1} : Set ℝ)

/-- The positive spin state `+1 \in \{-1, 1\}`. -/
def spinPos : Spin := ⟨1, by simp⟩

/-- The negative spin state `-1 \in \{-1, 1\}`. -/
def spinNeg : Spin := ⟨-1, by simp⟩

@[simp]
theorem coe_spinPos : (spinPos : ℝ) = 1 := rfl

@[simp]
theorem coe_spinNeg : (spinNeg : ℝ) = -1 := rfl

theorem spinPos_ne_spinNeg : spinPos ≠ spinNeg := by
  intro h
  have hval := congrArg Subtype.val h
  norm_num at hval

theorem spin_eq_pos_or_neg (x : Spin) : x = spinPos ∨ x = spinNeg := by
  rcases x with ⟨x, hx⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `Spin = \{-1, 1\}` is finite. -/
scoped instance instFiniteSpin : Finite Spin :=
  Set.Finite.to_subtype ((Set.finite_singleton (1 : ℝ)).insert (-1))

/-- `Spin = \{-1, 1\}` carries a canonical `Fintype` instance. -/
noncomputable scoped instance instFintypeSpin : Fintype Spin :=
  Fintype.ofFinite Spin

/-- The Bernoulli configuration space `\Omega = \mathbb{N} \to \{-1, 1\}`. -/
abbrev BernoulliSpace : Type := ℕ → Spin

/-- The Bernoulli configuration space `\Omega = \mathbb{N} \to \{-1, 1\}` is uncountable. -/
theorem uncountable_bernoulliSpace : Uncountable BernoulliSpace := by
  classical
  have : Nonempty BernoulliSpace := ⟨fun _ ↦ spinPos⟩
  refine uncountable_iff_forall_not_surjective.mpr fun f hf ↦ ?_
  obtain ⟨n, hn⟩ := hf (fun k ↦ if f k k = spinPos then spinNeg else spinPos)
  have hnn := congrFun hn n
  split_ifs at hnn with h
  · exact spinPos_ne_spinNeg (h.symm.trans hnn)
  · exact h hnn

/-- The canonical coordinate projection `\zeta_n(\omega) = \omega(n)` on `\Omega`. -/
def coordProj (n : ℕ) (ω : BernoulliSpace) : Spin := ω n

@[simp]
theorem coordProj_apply (n : ℕ) (ω : BernoulliSpace) : coordProj n ω = ω n := rfl

/-- The `\sigma`-algebra `\mathscr{F} = \sigma(\zeta_n ; n \ge 0)` generated by the coordinate
projections on `\Omega`. -/
@[instance_reducible]
def bernoulliSigma : MeasurableSpace BernoulliSpace :=
  ⨆ n : ℕ, MeasurableSpace.comap (coordProj n) inferInstance

theorem bernoulliSigma_def :
    bernoulliSigma = ⨆ n : ℕ, MeasurableSpace.comap (coordProj n) inferInstance := rfl

theorem bernoulliSigma_eq_pi : bernoulliSigma = MeasurableSpace.pi := rfl

/-- The single-site Bernoulli probability measure on `\{-1, 1\}` with parameter `p`, assigning
mass `p` to `+1` and `1 - p` to `-1`. -/
noncomputable def spinMeasure (p : ℝ) : Measure Spin :=
  ENNReal.ofReal p • Measure.dirac spinPos + ENNReal.ofReal (1 - p) • Measure.dirac spinNeg

theorem spinMeasure_def (p : ℝ) :
    spinMeasure p =
      ENNReal.ofReal p • Measure.dirac spinPos +
        ENNReal.ofReal (1 - p) • Measure.dirac spinNeg := rfl

@[simp]
theorem spinMeasure_singleton_pos (p : ℝ) :
    spinMeasure p {spinPos} = ENNReal.ofReal p := by
  simp [spinMeasure, spinPos_ne_spinNeg.symm]

@[simp]
theorem spinMeasure_singleton_neg (p : ℝ) :
    spinMeasure p {spinNeg} = ENNReal.ofReal (1 - p) := by
  simp [spinMeasure, spinPos_ne_spinNeg]

/-- `spinMeasure p` is a finite measure for every real parameter `p`. -/
instance instIsFiniteMeasureSpinMeasure (p : ℝ) : IsFiniteMeasure (spinMeasure p) := by
  rw [isFiniteMeasure_iff, spinMeasure]
  simp [ENNReal.add_lt_top]

theorem isProbabilityMeasure_spinMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (spinMeasure p) where
  measure_univ := by
    simp only [spinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- `spinMeasure p` is a probability measure whenever `0 ≤ p` and `p ≤ 1`. -/
instance instIsProbabilityMeasureSpinMeasure (p : ℝ) [Fact (0 ≤ p)] [Fact (p ≤ 1)] :
    IsProbabilityMeasure (spinMeasure p) :=
  isProbabilityMeasure_spinMeasure p Fact.out Fact.out

/-- The single-site spin measure `spinMeasure p` coincides with Mathlib's canonical
two-point Bernoulli distribution `ProbabilityTheory.bernoulliMeasure spinPos spinNeg`. -/
theorem spinMeasure_eq_bernoulliMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    spinMeasure p = ProbabilityTheory.bernoulliMeasure spinPos spinNeg ⟨p, hp0, hp1⟩ := by
  rw [spinMeasure_def, ProbabilityTheory.bernoulliMeasure_def,
    ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
  have h1 : (unitInterval.toNNReal ⟨p, hp0, hp1⟩ : ENNReal) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have h2 : (unitInterval.toNNReal (unitInterval.symm ⟨p, hp0, hp1⟩) : ENNReal) =
      ENNReal.ofReal (1 - p) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [h1, h2]

/-- Canonical equivalence between `Spin = \{-1, 1\}` and `Bool` sending `+1` to `true`
and `-1` to `false`. -/
noncomputable def spinBoolEquiv : Spin ≃ Bool where
  toFun x := @ite Bool (x = spinPos) (Classical.propDecidable _) true false
  invFun b := if b then spinPos else spinNeg
  left_inv x := by
    rcases spin_eq_pos_or_neg x with rfl | rfl
    · simp
    · simp [spinPos_ne_spinNeg.symm]
  right_inv b := by
    cases b <;> simp [spinPos_ne_spinNeg.symm]

@[simp]
theorem spinBoolEquiv_pos : spinBoolEquiv spinPos = true := by
  simp [spinBoolEquiv]

@[simp]
theorem spinBoolEquiv_neg : spinBoolEquiv spinNeg = false := by
  simp [spinBoolEquiv, spinPos_ne_spinNeg.symm]

@[simp]
theorem spinBoolEquiv_symm_true : spinBoolEquiv.symm true = spinPos := rfl

@[simp]
theorem spinBoolEquiv_symm_false : spinBoolEquiv.symm false = spinNeg := rfl

/-- Canonical measurable equivalence between `\Omega = \mathbb{N} \to \{-1, 1\}` and
`\mathbb{N} \to \mathrm{Bool}` induced coordinatewise by `spinBoolEquiv`. -/
noncomputable def bernoulliSpaceMeasurableEquiv : BernoulliSpace ≃ᵐ (ℕ → Bool) where
  toFun ω n := spinBoolEquiv (ω n)
  invFun η n := spinBoolEquiv.symm (η n)
  left_inv ω := funext fun n ↦ spinBoolEquiv.left_inv (ω n)
  right_inv η := funext fun n ↦ spinBoolEquiv.right_inv (η n)
  measurable_toFun :=
    Measurable.of_eval fun n ↦
      (measurable_of_finite spinBoolEquiv).comp (measurable_pi_apply n)
  measurable_invFun :=
    Measurable.of_eval fun n ↦
      (measurable_of_finite spinBoolEquiv.symm).comp (measurable_pi_apply n)

theorem bernoulliSpaceMeasurableEquiv_def :
    (bernoulliSpaceMeasurableEquiv : BernoulliSpace → (ℕ → Bool)) =
      fun ω n ↦ spinBoolEquiv (ω n) := rfl

@[simp]
theorem bernoulliSpaceMeasurableEquiv_apply (ω : BernoulliSpace) (n : ℕ) :
    bernoulliSpaceMeasurableEquiv ω n = spinBoolEquiv (ω n) := rfl

@[simp]
theorem bernoulliSpaceMeasurableEquiv_symm_apply (η : ℕ → Bool) (n : ℕ) :
    bernoulliSpaceMeasurableEquiv.symm η n = spinBoolEquiv.symm (η n) := rfl

/-- The infinite product Bernoulli measure `P` on `\Omega` associated with parameter sequence
`\theta : \mathbb{N} \to \mathbb{R}`. -/
noncomputable def bernoulliMeasure (θ : ℕ → ℝ) : Measure BernoulliSpace :=
  Measure.infinitePi (fun n ↦ spinMeasure (θ n))

theorem bernoulliMeasure_def (θ : ℕ → ℝ) :
    bernoulliMeasure θ = Measure.infinitePi (fun n ↦ spinMeasure (θ n)) := rfl

theorem isProbabilityMeasure_bernoulliMeasure (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    IsProbabilityMeasure (bernoulliMeasure θ) := by
  have hprob : ∀ n, IsProbabilityMeasure (spinMeasure (θ n)) :=
    fun n ↦ isProbabilityMeasure_spinMeasure (θ n) (hθ n).1.le (hθ n).2.le
  rw [bernoulliMeasure]
  infer_instance

/-- `bernoulliMeasure θ` is a probability measure when `0 < θ n < 1` for all `n`. -/
instance instIsProbabilityMeasureBernoulliMeasure (θ : ℕ → ℝ)
    [Fact (∀ n, 0 < θ n ∧ θ n < 1)] : IsProbabilityMeasure (bernoulliMeasure θ) :=
  isProbabilityMeasure_bernoulliMeasure θ Fact.out

/-- `bernoulliSpaceMeasurableEquiv` pushes `bernoulliMeasure θ` forward to
`ProbabilityTheory.bernoulliProdMeasure`. -/
theorem measurePreserving_bernoulliSpaceMeasurableEquiv (θ : ℕ → ℝ)
    (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    MeasurePreserving bernoulliSpaceMeasurableEquiv (bernoulliMeasure θ)
      (ProbabilityTheory.bernoulliProdMeasure
        (fun n ↦ ⟨θ n, (hθ n).1.le, (hθ n).2.le⟩)) := by
  have hprob : ∀ n, IsProbabilityMeasure (spinMeasure (θ n)) :=
    fun n ↦ isProbabilityMeasure_spinMeasure (θ n) (hθ n).1.le (hθ n).2.le
  refine ⟨bernoulliSpaceMeasurableEquiv.measurable, ?_⟩
  have hcoe : (bernoulliSpaceMeasurableEquiv : BernoulliSpace → (ℕ → Bool)) =
      fun ω n ↦ spinBoolEquiv (ω n) := rfl
  rw [hcoe, bernoulliMeasure_def,
    Measure.infinitePi_map_pi (fun n ↦ spinMeasure (θ n))
      (fun _ ↦ measurable_of_finite spinBoolEquiv),
    ProbabilityTheory.bernoulliProdMeasure_def]
  congr 1
  funext n
  rw [spinMeasure_eq_bernoulliMeasure (θ n) (hθ n).1.le (hθ n).2.le,
    ProbabilityTheory.map_bernoulliMeasure' _ _ (measurable_of_finite spinBoolEquiv),
    spinBoolEquiv_pos, spinBoolEquiv_neg]

private lemma spinMeasure_singleton_eq_ofReal (p : ℝ) (x : Spin) :
    spinMeasure p {x} =
      ENNReal.ofReal (p ^ ((1 + (x : ℝ)) / 2) * (1 - p) ^ ((1 - (x : ℝ)) / 2)) := by
  rcases spin_eq_pos_or_neg x with rfl | rfl
  · norm_num [spinMeasure_singleton_pos]
  · norm_num [spinMeasure_singleton_neg]

private lemma ofReal_prod_eq_prod_ofReal {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    ENNReal.ofReal (∏ a ∈ s, f a) = ∏ a ∈ s, ENNReal.ofReal (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s)),
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

private lemma cylinder_eq_finset_pi (s : Finset ℕ) (ε : s → Spin) :
    {ω : BernoulliSpace | ∀ i : s, coordProj i ω = ε i} =
      (s : Set ℕ).pi (fun n ↦ if hn : n ∈ s then {ε ⟨n, hn⟩} else Set.univ) := by
  ext ω
  simp only [Set.mem_ofPred_eq, coordProj_apply, Set.mem_pi, Finset.mem_coe, Subtype.forall]
  refine forall₂_congr fun n hn ↦ ?_
  simp [hn]

theorem bernoulliMeasure_cylinder (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (s : Finset ℕ) (ε : s → Spin) :
    bernoulliMeasure θ {ω | ∀ i : s, coordProj i ω = ε i} =
      ENNReal.ofReal
        (∏ i : s, (θ i) ^ ((1 + (ε i : ℝ)) / 2) * (1 - θ i) ^ ((1 - (ε i : ℝ)) / 2)) := by
  classical
  have hprob : ∀ n, IsProbabilityMeasure (spinMeasure (θ n)) :=
    fun n ↦ isProbabilityMeasure_spinMeasure (θ n) (hθ n).1.le (hθ n).2.le
  rw [cylinder_eq_finset_pi, bernoulliMeasure, Measure.infinitePi_pi]
  · have hprod :
        (∏ n ∈ s, spinMeasure (θ n) (if hn : n ∈ s then {ε ⟨n, hn⟩} else Set.univ)) =
          ∏ i : s, spinMeasure (θ i) {ε i} := by
      rw [← Finset.prod_coe_sort s]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [i.2]
    rw [hprod]
    simp_rw [fun i : s ↦ spinMeasure_singleton_eq_ofReal (θ i) (ε i)]
    symm
    refine ofReal_prod_eq_prod_ofReal Finset.univ _ fun i _ ↦ ?_
    have hi0 : 0 ≤ θ i := (hθ i).1.le
    have hi1 : 0 ≤ 1 - θ i := sub_nonneg.mpr (hθ i).2.le
    positivity
  · intro n _
    split_ifs
    exact measurableSet_singleton _

theorem existsUnique_bernoulliMeasure (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    ∃! P : Measure BernoulliSpace, IsProbabilityMeasure P ∧
      ∀ (s : Finset ℕ) (ε : s → Spin),
        P {ω | ∀ i : s, coordProj i ω = ε i} =
          ENNReal.ofReal
            (∏ i : s, (θ i) ^ ((1 + (ε i : ℝ)) / 2) * (1 - θ i) ^ ((1 - (ε i : ℝ)) / 2)) := by
  classical
  refine ⟨bernoulliMeasure θ,
    ⟨isProbabilityMeasure_bernoulliMeasure θ hθ, bernoulliMeasure_cylinder θ hθ⟩, ?_⟩
  rintro P ⟨_, hCyl⟩
  have hprob : ∀ n, IsProbabilityMeasure (spinMeasure (θ n)) :=
    fun n ↦ isProbabilityMeasure_spinMeasure (θ n) (hθ n).1.le (hθ n).2.le
  refine @Measure.eq_infinitePi _ _ _ (fun n ↦ spinMeasure (θ n)) hprob P fun s t _ ↦ ?_
  let A : Finset (s → Spin) := Finset.univ.filter (fun ε : s → Spin ↦ ∀ i : s, ε i ∈ t i.1)
  have hpi_eq : (s : Set ℕ).pi t =
      ⋃ ε ∈ A, {ω : BernoulliSpace | ∀ i : s, coordProj i ω = ε i} := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, coordProj_apply, Subtype.forall, A]
    refine ⟨fun h ↦ ⟨fun i ↦ ω i.1, fun i hi ↦ h i hi, fun _ _ ↦ rfl⟩, ?_⟩
    rintro ⟨ε, hεt, hωε⟩ i hi
    rw [hωε i hi]
    exact hεt i hi
  have hdisj : Set.PairwiseDisjoint (A : Set (s → Spin))
      (fun ε ↦ {ω : BernoulliSpace | ∀ i : s, coordProj i ω = ε i}) := by
    intro ε₁ _ ε₂ _ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext i
    exact (h1 i).symm.trans (h2 i)
  have hmeas : ∀ ε ∈ A, MeasurableSet {ω : BernoulliSpace | ∀ i : s, coordProj i ω = ε i} := by
    intro ε _
    have hset : {ω : BernoulliSpace | ∀ i : s, coordProj i ω = ε i} =
        ⋂ i : s, (fun ω : BernoulliSpace ↦ ω i.1) ⁻¹' {ε i} := by
      ext ω
      simp
    rw [hset]
    exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton _).preimage (measurable_pi_apply _)
  rw [hpi_eq, measure_biUnion_finset hdisj hmeas]
  have hterm : ∀ ε : s → Spin,
      P {ω : BernoulliSpace | ∀ i : s, coordProj i ω = ε i} =
        ∏ i : s, spinMeasure (θ i) {ε i} := by
    intro ε
    rw [hCyl s ε]
    simp_rw [fun i : s ↦ spinMeasure_singleton_eq_ofReal (θ i) (ε i)]
    refine ofReal_prod_eq_prod_ofReal Finset.univ _ fun i _ ↦ ?_
    have hi0 : 0 ≤ θ i := (hθ i).1.le
    have hi1 : 0 ≤ 1 - θ i := sub_nonneg.mpr (hθ i).2.le
    positivity
  simp_rw [hterm]
  rw [← Finset.prod_coe_sort s]
  have hsingle : ∀ i : s,
      spinMeasure (θ i) (t i.1) =
        ∑ x : Spin, if x ∈ t i.1 then spinMeasure (θ i) {x} else 0 := by
    intro i
    let B : Finset Spin := Finset.univ.filter (· ∈ t i.1)
    have ht_eq : t i.1 = ⋃ x ∈ B, ({x} : Set Spin) := by
      ext x
      simp [B]
    have hBdisj : Set.PairwiseDisjoint (B : Set Spin) (fun x ↦ ({x} : Set Spin)) :=
      fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    have hBmeas : ∀ x ∈ B, MeasurableSet ({x} : Set Spin) :=
      fun x _ ↦ measurableSet_singleton x
    rw [← Finset.sum_filter]
    conv_lhs => rw [ht_eq, measure_biUnion_finset hBdisj hBmeas]
  simp_rw [hsingle, Fintype.prod_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  split_ifs with hε
  · exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left (hε i)).symm
  · push Not at hε
    obtain ⟨i₀, hi₀⟩ := hε
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm

private lemma map_tuple_singleton_eq (P : Measure BernoulliSpace)
    (k : ℕ) (n : Fin k ↪ ℕ) (ε : Fin k → Spin) :
    (P.map (fun ω (j : Fin k) ↦ coordProj (n j) ω)) {ε} =
      P {ω : BernoulliSpace | ∀ j : Fin k, coordProj (n j) ω = ε j} := by
  have hf : Measurable (fun ω (j : Fin k) ↦ coordProj (n j) ω) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (n j)
  rw [Measure.map_apply hf (measurableSet_singleton ε)]
  congr 1
  ext ω
  simp [funext_iff]

/-- Equation `(2.2)` for `bernoulliMeasure θ`: pushforward distribution of any `k`-tuple
`(\zeta_{n_1}, \dots, \zeta_{n_k})` of distinct coordinate projections. -/
theorem bernoulliMeasure_map_tuple (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (k : ℕ) (n : Fin k ↪ ℕ) (ε : Fin k → Spin) :
    ((bernoulliMeasure θ).map (fun ω (j : Fin k) ↦ coordProj (n j) ω)) {ε} =
      ENNReal.ofReal
        (∏ j : Fin k,
          (θ (n j)) ^ ((1 + (ε j : ℝ)) / 2) * (1 - θ (n j)) ^ ((1 - (ε j : ℝ)) / 2)) := by
  classical
  rw [map_tuple_singleton_eq]
  let s : Finset ℕ := Finset.univ.map n
  let e : Fin k ≃ s :=
    { toFun := fun j ↦ ⟨n j, Finset.mem_map_of_mem n (Finset.mem_univ j)⟩
      invFun := fun i ↦ Classical.choose (Finset.mem_map.mp i.2)
      left_inv := fun j ↦ n.injective
        (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem n (Finset.mem_univ j)))).2
      right_inv := fun i ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp i.2)).2 }
  let ε' : s → Spin := fun i ↦ ε (e.symm i)
  have hset : {ω : BernoulliSpace | ∀ j : Fin k, coordProj (n j) ω = ε j} =
      {ω : BernoulliSpace | ∀ i : s, coordProj i ω = ε' i} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
    · have hi : (i : ℕ) = n (e.symm i) :=
        (Classical.choose_spec (Finset.mem_map.mp i.2)).2.symm
      rw [hi]
      exact h (e.symm i)
    · have hj : ε j = ε' (e j) := by simp [ε']
      rw [hj]
      exact h (e j)
  rw [hset, bernoulliMeasure_cylinder θ hθ s ε']
  congr 1
  refine Fintype.prod_equiv (M := ℝ) e.symm _ _ fun i ↦ ?_
  have hi : n (e.symm i) = i := (Classical.choose_spec (Finset.mem_map.mp i.2)).2
  have hi' : ε (e.symm i) = ε' i := rfl
  rw [hi, hi']

/-- Kolmogorov existence and uniqueness (Equation `(2.2)`) for the Bernoulli measure `P`
characterized by all `k \ge 1` ordered-tuple marginal distributions. -/
theorem existsUnique_bernoulliMeasure_tuple (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    ∃! P : Measure BernoulliSpace, IsProbabilityMeasure P ∧
      ∀ (k : ℕ), 0 < k → ∀ (n : Fin k ↪ ℕ) (ε : Fin k → Spin),
        (P.map (fun ω (j : Fin k) ↦ coordProj (n j) ω)) {ε} =
          ENNReal.ofReal
            (∏ j : Fin k,
              (θ (n j)) ^ ((1 + (ε j : ℝ)) / 2) * (1 - θ (n j)) ^ ((1 - (ε j : ℝ)) / 2)) := by
  classical
  refine ⟨bernoulliMeasure θ,
    ⟨isProbabilityMeasure_bernoulliMeasure θ hθ,
      fun k _ n ε ↦ bernoulliMeasure_map_tuple θ hθ k n ε⟩, ?_⟩
  rintro P ⟨hP, hTuple⟩
  refine (existsUnique_bernoulliMeasure θ hθ).unique ⟨hP, fun s ε ↦ ?_⟩
    ⟨isProbabilityMeasure_bernoulliMeasure θ hθ, bernoulliMeasure_cylinder θ hθ⟩
  by_cases hs : s.Nonempty
  · let e : Fin s.card ≃ s := s.equivFin.symm
    let k : ℕ := s.card
    have hk : 0 < k := Finset.card_pos.mpr hs
    let n : Fin k ↪ ℕ := ⟨fun j ↦ (e j : ℕ), fun j₁ j₂ h ↦ e.injective (Subtype.ext h)⟩
    let ε' : Fin k → Spin := fun j ↦ ε (e j)
    have hset : {ω : BernoulliSpace | ∀ i : s, coordProj i ω = ε i} =
        {ω : BernoulliSpace | ∀ j : Fin k, coordProj (n j) ω = ε' j} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun h j ↦ h (e j), fun h i ↦ ?_⟩
      have hi : e (e.symm i) = i := e.apply_symm_apply i
      rw [← hi]
      exact h (e.symm i)
    rw [hset, ← map_tuple_singleton_eq, hTuple k hk n ε']
    congr 1
    exact Fintype.prod_equiv (M := ℝ) e _ _ fun j ↦ rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    have huniv : {ω : BernoulliSpace | ∀ i : (∅ : Finset ℕ), coordProj i ω = ε i} =
        Set.univ := by
      ext ω
      simp
    rw [huniv, measure_univ]
    simp

/-! ### Section 2: `L^2(\Omega, \mathscr{F}, P)` and the Canonical Orthonormal Basis -/

/-- The Hilbert space `\mathfrak{h} = L^2(\Omega, \mathscr{F}, P)` of complex-valued
square-integrable Bernoulli functionals. -/
abbrev BernoulliL2 (θ : ℕ → ℝ) : Type :=
  MeasureTheory.Lp ℂ 2 (bernoulliMeasure θ)

theorem bernoulliL2_inner_eq (θ : ℕ → ℝ) (ξ η : BernoulliL2 θ) :
    inner ℂ ξ η = ∫ ω, starRingEnd ℂ (ξ ω) * η ω ∂(bernoulliMeasure θ) := by
  simp_rw [MeasureTheory.L2.inner_def, RCLike.inner_apply']

private noncomputable def stdSpinVal (θ : ℕ → ℝ) (n : ℕ) (x : Spin) : ℝ :=
  ((x : ℝ) + 1 - 2 * θ n) / (2 * Real.sqrt (θ n * (1 - θ n)))

/-- The standardized canonical projection
`Z_n = \frac{\zeta_n + 1 - 2\theta_n}{2\sqrt{\theta_n(1 - \theta_n)}}`. -/
noncomputable def stdSpinFun (θ : ℕ → ℝ) (n : ℕ) (ω : BernoulliSpace) : ℝ :=
  ((ω n : ℝ) + 1 - 2 * θ n) / (2 * Real.sqrt (θ n * (1 - θ n)))

theorem stdSpinFun_def (θ : ℕ → ℝ) (n : ℕ) (ω : BernoulliSpace) :
    stdSpinFun θ n ω = ((ω n : ℝ) + 1 - 2 * θ n) / (2 * Real.sqrt (θ n * (1 - θ n))) := rfl

/-- The canonical Walsh functional `Z_\sigma = \prod_{j \in \sigma} Z_j` for `\sigma \in \Gamma`. -/
noncomputable def walshFun (θ : ℕ → ℝ) (σ : Gamma) (ω : BernoulliSpace) : ℂ :=
  ∏ j ∈ σ, (stdSpinFun θ j ω : ℂ)

theorem walshFun_def (θ : ℕ → ℝ) (σ : Gamma) (ω : BernoulliSpace) :
    walshFun θ σ ω = ∏ j ∈ σ, (stdSpinFun θ j ω : ℂ) := rfl

@[simp]
theorem walshFun_empty (θ : ℕ → ℝ) (ω : BernoulliSpace) : walshFun θ ∅ ω = 1 := by
  simp [walshFun]

theorem walshFun_insert (θ : ℕ → ℝ) {k : ℕ} {σ : Gamma} (hk : k ∉ σ) (ω : BernoulliSpace) :
    walshFun θ (insert k σ) ω = (stdSpinFun θ k ω : ℂ) * walshFun θ σ ω := by
  simp [walshFun, Finset.prod_insert hk]

private lemma measurable_walshFun (θ : ℕ → ℝ) (σ : Gamma) :
    Measurable (walshFun θ σ) := by
  classical
  refine Finset.measurable_prod σ fun j _ ↦ ?_
  have houter : Measurable (fun x : Spin ↦ (stdSpinVal θ j x : ℂ)) :=
    measurable_of_finite _
  exact houter.comp (measurable_pi_apply j)

theorem memLp_walshFun (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    MeasureTheory.MemLp (walshFun θ σ) 2 (bernoulliMeasure θ) := by
  classical
  have hprob : IsProbabilityMeasure (bernoulliMeasure θ) :=
    isProbabilityMeasure_bernoulliMeasure θ hθ
  let fσ : (σ → Spin) → ℂ := fun y ↦ ∏ j : σ, (stdSpinVal θ j.1 (y j) : ℂ)
  have hfac : ∀ ω : BernoulliSpace, walshFun θ σ ω = fσ (σ.restrict ω) :=
    fun ω ↦ (Finset.prod_coe_sort σ (fun j ↦ (stdSpinFun θ j ω : ℂ))).symm
  obtain ⟨y₀, hy₀⟩ := Finite.exists_max (fun y : (σ → Spin) ↦ ‖fσ y‖)
  refine MeasureTheory.MemLp.of_bound (measurable_walshFun θ σ).aestronglyMeasurable ‖fσ y₀‖ ?_
  filter_upwards with ω
  rw [hfac ω]
  exact hy₀ (σ.restrict ω)

/-- The `L^2(\Omega, \mathscr{F}, P)` equivalence class of the Walsh functional `Z_\sigma`. -/
noncomputable def walshL2 (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    BernoulliL2 θ :=
  (memLp_walshFun θ hθ σ).toLp (walshFun θ σ)

theorem walshL2_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    walshL2 θ hθ σ = (memLp_walshFun θ hθ σ).toLp (walshFun θ σ) := rfl

theorem coeFn_walshL2 (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    ⇑(walshL2 θ hθ σ) =ᵐ[bernoulliMeasure θ] walshFun θ σ :=
  MeasureTheory.MemLp.coeFn_toLp (memLp_walshFun θ hθ σ)

private lemma integral_spinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Spin → E) :
    ∫ x, f x ∂(spinMeasure p) = p • f spinPos + (1 - p) • f spinNeg := by
  have h1 : Integrable f (ENNReal.ofReal p • Measure.dirac spinPos) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac spinNeg) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [spinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma integral_stdSpinVal_eq_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ x : Spin, (stdSpinVal (fun _ ↦ p) 0 x : ℂ) ∂(spinMeasure p) = 0 := by
  rw [integral_spinMeasure p hp0.le hp1.le]
  have hreal :
      p * stdSpinVal (fun _ ↦ p) 0 spinPos + (1 - p) * stdSpinVal (fun _ ↦ p) 0 spinNeg = 0 := by
    simp only [stdSpinVal, coe_spinPos, coe_spinNeg]
    ring
  simpa [Complex.real_smul] using congrArg Complex.ofReal hreal

private lemma integral_stdSpinVal_sq_eq_one (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ x : Spin, (stdSpinVal (fun _ ↦ p) 0 x : ℂ) * (stdSpinVal (fun _ ↦ p) 0 x : ℂ)
      ∂(spinMeasure p) = 1 := by
  rw [integral_spinMeasure p hp0.le hp1.le]
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hne : Real.sqrt (p * (1 - p)) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hreal :
      p * (stdSpinVal (fun _ ↦ p) 0 spinPos * stdSpinVal (fun _ ↦ p) 0 spinPos) +
        (1 - p) * (stdSpinVal (fun _ ↦ p) 0 spinNeg * stdSpinVal (fun _ ↦ p) 0 spinNeg) = 1 := by
    simp only [stdSpinVal, coe_spinPos, coe_spinNeg]
    field_simp
    rw [Real.sq_sqrt hpos.le]
    ring
  simpa [Complex.real_smul] using congrArg Complex.ofReal hreal

private lemma conj_walshFun (θ : ℕ → ℝ) (σ : Gamma) (ω : BernoulliSpace) :
    starRingEnd ℂ (walshFun θ σ ω) = walshFun θ σ ω := by
  simp [walshFun, map_prod]

theorem inner_walshL2 (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ τ : Gamma) :
    inner ℂ (walshL2 θ hθ σ) (walshL2 θ hθ τ) = if σ = τ then 1 else 0 := by
  classical
  have hprob : ∀ n, IsProbabilityMeasure (spinMeasure (θ n)) :=
    fun n ↦ isProbabilityMeasure_spinMeasure (θ n) (hθ n).1.le (hθ n).2.le
  rw [bernoulliL2_inner_eq]
  have hae :
      (fun ω ↦ starRingEnd ℂ ((walshL2 θ hθ σ) ω) * (walshL2 θ hθ τ) ω) =ᵐ[bernoulliMeasure θ]
        (fun ω ↦ walshFun θ σ ω * walshFun θ τ ω) := by
    filter_upwards [coeFn_walshL2 θ hθ σ, coeFn_walshL2 θ hθ τ] with ω hσ hτ
    rw [hσ, hτ, conj_walshFun]
  rw [integral_congr_ae hae]
  let S : Finset ℕ := σ ∪ τ
  let factor : ℕ → Spin → ℂ := fun j x ↦
    (if j ∈ σ then (stdSpinVal θ j x : ℂ) else 1) *
      (if j ∈ τ then (stdSpinVal θ j x : ℂ) else 1)
  have hprod_eq : ∀ ω : BernoulliSpace,
      walshFun θ σ ω * walshFun θ τ ω = ∏ j : S, factor j.1 ((S.restrict ω) j) := by
    intro ω
    have h1 : (∏ j : S, factor j.1 ((S.restrict ω) j)) = ∏ j ∈ S, factor j (ω j) :=
      Finset.prod_coe_sort S (fun j ↦ factor j (ω j))
    rw [h1]
    simp only [factor, S, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, walshFun, stdSpinFun,
      stdSpinVal]
  simp_rw [hprod_eq]
  let G : (S → Spin) → ℂ := fun y ↦ ∏ j : S, factor j.1 (y j)
  have hG_meas : AEStronglyMeasurable G (Measure.pi (fun j : S ↦ spinMeasure (θ j.1))) :=
    (measurable_of_finite G).aestronglyMeasurable
  rw [bernoulliMeasure, integral_restrict_infinitePi (fun n ↦ spinMeasure (θ n)) hG_meas,
    integral_fintype_prod_eq_prod]
  have hcoord : ∀ j : S,
      ∫ x : Spin, factor j.1 x ∂(spinMeasure (θ j.1)) =
        if (j.1 ∈ σ ↔ j.1 ∈ τ) then 1 else 0 := by
    intro j
    by_cases hσ : j.1 ∈ σ <;> by_cases hτ : j.1 ∈ τ
    · simp only [factor, hσ, hτ, ↓reduceIte]
      simpa [stdSpinVal] using integral_stdSpinVal_sq_eq_one (θ j.1) (hθ j.1).1 (hθ j.1).2
    · simp only [factor, hσ, hτ, ↓reduceIte, mul_one]
      simpa [stdSpinVal] using integral_stdSpinVal_eq_zero (θ j.1) (hθ j.1).1 (hθ j.1).2
    · simp only [factor, hσ, hτ, ↓reduceIte, one_mul]
      simpa [stdSpinVal] using integral_stdSpinVal_eq_zero (θ j.1) (hθ j.1).1 (hθ j.1).2
    · exfalso
      rcases Finset.mem_union.mp j.2 with h | h
      · exact hσ h
      · exact hτ h
  simp_rw [hcoord]
  split_ifs with heq
  · subst heq
    simp
  · have hex : ∃ j : S, ¬ (j.1 ∈ σ ↔ j.1 ∈ τ) := by
      by_contra hall
      push Not at hall
      apply heq
      ext k
      by_cases hk : k ∈ S
      · exact hall ⟨k, hk⟩
      · simp only [S, Finset.mem_union, not_or] at hk
        exact iff_of_false hk.1 hk.2
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

theorem orthonormal_walshL2 (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    Orthonormal ℂ (walshL2 θ hθ) := by
  rw [orthonormal_iff_ite]
  exact inner_walshL2 θ hθ

private lemma spin_fun_eq_affine (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (n : ℕ) (φ : Spin → ℂ) (x : Spin) :
    φ x =
      ((θ n : ℂ) * φ spinPos + ((1 - θ n : ℝ) : ℂ) * φ spinNeg) +
        ((Real.sqrt (θ n * (1 - θ n)) : ℂ) * (φ spinPos - φ spinNeg)) *
          (stdSpinVal θ n x : ℂ) := by
  have hpos : 0 < θ n * (1 - θ n) := mul_pos (hθ n).1 (sub_pos.mpr (hθ n).2)
  have hne : (Real.sqrt (θ n * (1 - θ n)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  rcases spin_eq_pos_or_neg x with rfl | rfl
  · simp only [stdSpinVal, coe_spinPos]
    push_cast
    field_simp
    ring
  · simp only [stdSpinVal, coe_spinNeg]
    push_cast
    field_simp
    ring

private lemma finset_restrict_fun_eq_sum_walsh (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (s : Finset ℕ) (F : (s → Spin) → ℂ) :
    ∃ c : Gamma → ℂ, ∀ ω : BernoulliSpace,
      F (s.restrict ω) = ∑ σ ∈ s.powerset, c σ * walshFun θ σ ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ F (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)), fun ω ↦ ?_⟩
    simp only [Finset.powerset_empty, Finset.sum_singleton, walshFun_empty, mul_one]
    congr 1
    exact Subsingleton.elim _ _
  | insert a s ha ih =>
    let extend : Spin → (s → Spin) → (↥(insert a s) → Spin) :=
      fun v η i ↦ if hi : i.1 = a then v else η ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
    have hext : ∀ ω : BernoulliSpace, extend (ω a) (s.restrict ω) = (insert a s).restrict ω := by
      intro ω
      ext i
      simp only [extend, Finset.restrict_def]
      split_ifs with hi
      · rw [hi]
      · rfl
    let F0 : (s → Spin) → ℂ := fun η ↦
      (θ a : ℂ) * F (extend spinPos η) + ((1 - θ a : ℝ) : ℂ) * F (extend spinNeg η)
    let F1 : (s → Spin) → ℂ := fun η ↦
      (Real.sqrt (θ a * (1 - θ a)) : ℂ) * (F (extend spinPos η) - F (extend spinNeg η))
    obtain ⟨c0, hc0⟩ := ih F0
    obtain ⟨c1, hc1⟩ := ih F1
    refine ⟨fun σ ↦ if a ∈ σ then c1 (σ.erase a) else c0 σ, fun ω ↦ ?_⟩
    have hsplit : F ((insert a s).restrict ω) =
        F0 (s.restrict ω) + F1 (s.restrict ω) * (stdSpinFun θ a ω : ℂ) := by
      rw [← hext ω]
      exact spin_fun_eq_affine θ hθ a (fun v ↦ F (extend v (s.restrict ω))) (ω a)
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro σ hσ1 hσ2
      rw [Finset.mem_powerset] at hσ1
      rw [Finset.mem_image] at hσ2
      obtain ⟨τ, _, rfl⟩ := hσ2
      exact ha (hσ1 (Finset.mem_insert_self a τ))
    have hinj : Set.InjOn (insert a) (s.powerset : Set Gamma) := by
      intro τ₁ hτ₁ τ₂ hτ₂ hEq
      have h1 : a ∉ τ₁ := fun h ↦ ha (Finset.mem_powerset.mp hτ₁ h)
      have h2 : a ∉ τ₂ := fun h ↦ ha (Finset.mem_powerset.mp hτ₂ h)
      rw [← Finset.erase_insert h1, hEq, Finset.erase_insert h2]
    rw [hsplit, Finset.powerset_insert, Finset.sum_union hdisj]
    have hsum0 :
        (∑ σ ∈ s.powerset, (if a ∈ σ then c1 (σ.erase a) else c0 σ) * walshFun θ σ ω) =
          F0 (s.restrict ω) := by
      rw [hc0 ω]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have haσ : a ∉ σ := fun h ↦ ha (Finset.mem_powerset.mp hσ h)
      rw [ite_eq_right haσ]
    have hsum1 :
        (∑ σ ∈ s.powerset.image (insert a),
          (if a ∈ σ then c1 (σ.erase a) else c0 σ) * walshFun θ σ ω) =
          F1 (s.restrict ω) * (stdSpinFun θ a ω : ℂ) := by
      rw [Finset.sum_image hinj, hc1 ω, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have haτ : a ∉ τ := fun h ↦ ha (Finset.mem_powerset.mp hτ h)
      rw [ite_eq_left (Finset.mem_insert_self a τ), Finset.erase_insert haτ,
        walshFun_insert θ haτ ω]
      ring
    rw [hsum0, hsum1]

theorem orthogonal_span_walshL2_eq_bot (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    (Submodule.span ℂ (Set.range (walshL2 θ hθ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hprob : IsProbabilityMeasure (bernoulliMeasure θ) :=
    isProbabilityMeasure_bernoulliMeasure θ hθ
  have horth : ∀ σ : Gamma,
      ∫ ω, starRingEnd ℂ (walshFun θ σ ω) * f ω ∂(bernoulliMeasure θ) = 0 := by
    intro σ
    have hmem : walshL2 θ hθ σ ∈ Submodule.span ℂ (Set.range (walshL2 θ hθ)) :=
      Submodule.subset_span (Set.mem_range_self σ)
    have hinn : inner ℂ (walshL2 θ hθ σ) f = 0 := (Submodule.mem_orthogonal _ f).mp hf _ hmem
    rw [bernoulliL2_inner_eq] at hinn
    have hae : (fun ω ↦ starRingEnd ℂ ((walshL2 θ hθ σ) ω) * f ω) =ᵐ[bernoulliMeasure θ]
        (fun ω ↦ starRingEnd ℂ (walshFun θ σ ω) * f ω) := by
      filter_upwards [coeFn_walshL2 θ hθ σ] with ω hω
      rw [hω]
    rwa [← integral_congr_ae hae]
  have hcyl : ∀ A ∈ measurableCylinders (fun _ : ℕ ↦ Spin),
      ∫ ω in A, f ω ∂(bernoulliMeasure θ) = 0 := by
    intro A hA
    rw [mem_measurableCylinders] at hA
    obtain ⟨s, S, hSm, rfl⟩ := hA
    obtain ⟨c, hc⟩ := finset_restrict_fun_eq_sum_walsh θ hθ s (S.indicator (fun _ ↦ (1 : ℂ)))
    have hind : ∀ ω : BernoulliSpace,
        (cylinder s S).indicator f ω =
          ∑ σ ∈ s.powerset,
            starRingEnd ℂ (c σ) * (starRingEnd ℂ (walshFun θ σ ω) * f ω) := by
      intro ω
      have h1 : (cylinder s S).indicator (fun _ ↦ (1 : ℂ)) ω =
          S.indicator (fun _ ↦ (1 : ℂ)) (s.restrict ω) := rfl
      have hconj : starRingEnd ℂ ((cylinder s S).indicator (fun _ ↦ (1 : ℂ)) ω) =
          (cylinder s S).indicator (fun _ ↦ (1 : ℂ)) ω := by
        by_cases hω : ω ∈ cylinder s S <;> simp [hω]
      have hexp : (cylinder s S).indicator (fun _ ↦ (1 : ℂ)) ω =
          ∑ σ ∈ s.powerset, starRingEnd ℂ (c σ) * starRingEnd ℂ (walshFun θ σ ω) := by
        rw [← hconj, h1, hc ω, map_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_mul]
      calc
        (cylinder s S).indicator f ω
          = (cylinder s S).indicator (fun _ ↦ (1 : ℂ)) ω * f ω := by
            by_cases hω : ω ∈ cylinder s S <;> simp [hω]
        _ = (∑ σ ∈ s.powerset, starRingEnd ℂ (c σ) * starRingEnd ℂ (walshFun θ σ ω)) * f ω := by
            rw [hexp]
        _ = ∑ σ ∈ s.powerset,
              starRingEnd ℂ (c σ) * (starRingEnd ℂ (walshFun θ σ ω) * f ω) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            ring
    have hint_term : ∀ σ ∈ s.powerset,
        Integrable (fun ω ↦ starRingEnd ℂ (c σ) * (starRingEnd ℂ (walshFun θ σ ω) * f ω))
          (bernoulliMeasure θ) := by
      intro σ _
      have hintL2 : Integrable (fun ω ↦ inner ℂ ((walshL2 θ hθ σ) ω) (f ω))
          (bernoulliMeasure θ) :=
        MeasureTheory.L2.integrable_inner (walshL2 θ hθ σ) f
      have hae : (fun ω ↦ inner ℂ ((walshL2 θ hθ σ) ω) (f ω)) =ᵐ[bernoulliMeasure θ]
          (fun ω ↦ starRingEnd ℂ (walshFun θ σ ω) * f ω) := by
        filter_upwards [coeFn_walshL2 θ hθ σ] with ω hω
        rw [RCLike.inner_apply', hω]
      exact (hintL2.congr hae).const_mul (starRingEnd ℂ (c σ))
    rw [← integral_indicator hSm.cylinder]
    simp_rw [hind]
    rw [integral_finsetSum _ hint_term]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [integral_const_mul, horth σ, mul_zero]
  have huniv : ∫ ω, f ω ∂(bernoulliMeasure θ) = 0 := by
    rw [← setIntegral_univ]
    exact hcyl Set.univ (univ_mem_measurableCylinders _)
  have hf_int : Integrable f (bernoulliMeasure θ) := (Lp.memLp f).integrable one_le_two
  have hall : ∀ u : Set BernoulliSpace, MeasurableSet u →
      ∫ ω in u, f ω ∂(bernoulliMeasure θ) = 0 :=
    TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders hf_int huniv hcyl
  have hae_zero : (f : BernoulliSpace → ℂ) =ᵐ[bernoulliMeasure θ] 0 :=
    Lp.ae_eq_zero_of_forall_setIntegral_eq_zero f (by norm_num) (by norm_num)
      (fun u _ _ ↦ hf_int.integrableOn) (fun u hu _ ↦ hall u hu)
  ext1
  exact hae_zero.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := bernoulliMeasure θ)).symm

/-- The canonical Hilbert basis `\{Z_\sigma \mid \sigma \in \Gamma\}` of
`\mathfrak{h} = L^2(\Omega, \mathscr{F}, P)`. -/
noncomputable def canonicalBasis (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    HilbertBasis Gamma ℂ (BernoulliL2 θ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_walshL2 θ hθ)
    (orthogonal_span_walshL2_eq_bot θ hθ)

@[simp]
theorem canonicalBasis_apply (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    canonicalBasis θ hθ σ = walshL2 θ hθ σ := by
  simp [canonicalBasis]

/-- The Hilbert space `\mathfrak{h} = L^2(\Omega, \mathscr{F}, P)` is infinite-dimensional. -/
theorem not_finiteDimensional_bernoulliL2 (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    ¬ FiniteDimensional ℂ (BernoulliL2 θ) := by
  intro hfd
  have : Finite Gamma := (orthonormal_walshL2 θ hθ).linearIndependent.finite
  exact not_finite Gamma

end Papers.arxiv_2212_00020
