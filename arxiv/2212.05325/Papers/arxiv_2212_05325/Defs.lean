module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Core Definitions for Equivalence Classes of Probability Measures on $\mathbb{Z}_2^3$

This module defines characteristic functions of probability measures on locally compact abelian
groups, equivalence of probability measures by the modulus of their characteristic functions,
trivial equivalence classes, generalized Poisson distributions (via
`TauCeti.Probability.compoundPoissonMeasure` and `MeasureTheory.Measure.convolutionPower`), and the
subgroup and mass conditions characterizing the trivial equivalence class on $\mathbb{Z}_2^3$.

## Main declarations

* `charFun`: characteristic function $\widehat{\mu}(y) = \int_X (x, y) \, \mu(dx)$ (`eq1`).
* `AreEquivalent`: equivalence $\mu \sim \nu$ via $|\widehat{\nu}(y)| = |\widehat{\mu}(y)|$ (`eq2`).
* `HasTrivialEquivalenceClass`: the class $TEC(X)$ of probability measures whose equivalence
  class consists solely of shifts and centrally symmetric shifts.
* `generalizedPoisson`: the generalized Poisson distribution $\Pi_\rho$ with spectral measure
  $\rho$, defined via `TauCeti.Probability.compoundPoissonMeasure`.
* `Z2Pow`, `Z2Cube`, `x₀`, `x₁`, `x₂`, `x₃`, `x₄`, `x₅`, `x₆`, `x₇`, `x₀_def`, `x₁_def`,
  `x₂_def`, `x₃_def`, `x₄_def`, `x₅_def`, `x₆_def`, `x₇_def`: the group $\mathbb{Z}_2^l$, standard
  enumeration of $\mathbb{Z}_2^3$, and their defining equalities.
* `z2CircleChar`, `z2CircleChar_eq_prod_zmod`: circle-valued characters and their product form
  via `AddChar.zmod 2`.
* `A1`, `A2`, `InU`, `InV`, `InW`, `SatisfiesMainConditions`: the subgroup families and mass
  conditions on $\mathbb{Z}_2^3$.

## Source correspondence

* `main.tex`, Sections 1 and 2 (`eq1`, `eq2`, `eq3`, `eq4`,
  `eq5`, `eq6`, Definitions 1–6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory
open scoped ENNReal NNReal

section GeneralGroup

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X]

/-- The characteristic function $\widehat{\mu}(y) = \int_X (x, y) \, \mu(dx)$ of a measure $\mu$
on an additive group $X$ evaluated at a circle-valued character
$y : \mathrm{AddChar}\ X\ \mathrm{Circle}$. -/
noncomputable def charFun (μ : Measure X) (y : AddChar X Circle) : ℂ :=
  ∫ x, (y x : ℂ) ∂μ

lemma charFun_def (μ : Measure X) (y : AddChar X Circle) :
    charFun μ y = ∫ x, (y x : ℂ) ∂μ := by
  rw [charFun]

/-- Two measures $\mu$ and $\nu$ on a topological additive group $X$ are equivalent
($\mu \sim \nu$) if their characteristic functions have equal modulus at every continuous
character $y$. -/
def AreEquivalent [TopologicalSpace X] (μ ν : Measure X) : Prop :=
  ∀ y : AddChar X Circle, Continuous y → ‖charFun ν y‖ = ‖charFun μ y‖

lemma areEquivalent_iff [TopologicalSpace X] (μ ν : Measure X) :
    AreEquivalent μ ν ↔ ∀ y : AddChar X Circle, Continuous y → ‖charFun ν y‖ = ‖charFun μ y‖ :=
  Iff.rfl

/-- Equivalence of measures is reflexive. -/
theorem AreEquivalent.refl [TopologicalSpace X] (μ : Measure X) : AreEquivalent μ μ :=
  fun _ _ ↦ rfl

/-- Equivalence of measures is symmetric. -/
theorem AreEquivalent.symm [TopologicalSpace X] {μ ν : Measure X} (h : AreEquivalent μ ν) :
    AreEquivalent ν μ :=
  fun y hy ↦ (h y hy).symm

/-- Equivalence of measures is transitive. -/
theorem AreEquivalent.trans [TopologicalSpace X] {μ ν ρ : Measure X}
    (h₁ : AreEquivalent μ ν) (h₂ : AreEquivalent ν ρ) : AreEquivalent μ ρ :=
  fun y hy ↦ (h₂ y hy).trans (h₁ y hy)

/-- The shift $\mu_x$ of a measure $\mu$ by $x \in X$, defined by $\mu_x(E) = \mu(E + x)$,
i.e., the pushforward of $\mu$ under $z \mapsto z - x$. -/
noncomputable def shiftMeasure (μ : Measure X) (x : X) : Measure X :=
  μ.map (fun z ↦ z - x)

lemma shiftMeasure_def (μ : Measure X) (x : X) :
    shiftMeasure μ x = μ.map (fun z ↦ z - x) := by
  rw [shiftMeasure]

/-- The centrally symmetric measure $\mu^-$ defined by $\mu^-(E) = \mu(-E)$, i.e., the
pushforward of $\mu$ under negation. -/
noncomputable def negMeasure (μ : Measure X) : Measure X :=
  μ.map Neg.neg

lemma negMeasure_def (μ : Measure X) :
    negMeasure μ = μ.map Neg.neg := by
  rw [negMeasure]

/-- A measure $\mu$ on a topological additive group $X$ has a trivial equivalence class
($\mu \in TEC(X)$) if $\mu$ is a probability measure and every probability measure $\nu$
equivalent to $\mu$ is either a shift $\mu_x$ or a centrally symmetric shift $(\mu_x)^-$. -/
def HasTrivialEquivalenceClass [TopologicalSpace X] (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ ν : Measure X, IsProbabilityMeasure ν → AreEquivalent μ ν →
      ∃ x : X, ν = shiftMeasure μ x ∨ ν = negMeasure (shiftMeasure μ x)

lemma hasTrivialEquivalenceClass_iff [TopologicalSpace X] (μ : Measure X) :
    HasTrivialEquivalenceClass μ ↔
      IsProbabilityMeasure μ ∧
        ∀ ν : Measure X, IsProbabilityMeasure ν → AreEquivalent μ ν →
          ∃ x : X, ν = shiftMeasure μ x ∨ ν = negMeasure (shiftMeasure μ x) :=
  Iff.rfl

/-- The generalized Poisson distribution $\Pi_\rho = e^{-\rho(X)} \sum_{k=0}^\infty \frac{1}{k!}
\rho^{*k}$ with spectral measure $\rho$, realized via
`TauCeti.Probability.compoundPoissonMeasure`. -/
noncomputable def generalizedPoisson (ρ : Measure X) : Measure X :=
  TauCeti.Probability.compoundPoissonMeasure (ρ.real Set.univ).toNNReal ((ρ Set.univ)⁻¹ • ρ)

lemma generalizedPoisson_def (ρ : Measure X) :
    generalizedPoisson ρ =
      TauCeti.Probability.compoundPoissonMeasure (ρ.real Set.univ).toNNReal
        ((ρ Set.univ)⁻¹ • ρ) := by
  rw [generalizedPoisson]

/-- Generalized Poisson distribution of a scalar multiple `λ • m` of a probability measure `m`. -/
theorem generalizedPoisson_smul_prob (lam : ℝ) (hlam : 0 ≤ lam) (m : Measure X)
    [IsProbabilityMeasure m] :
    generalizedPoisson (ENNReal.ofReal lam • m) =
      TauCeti.Probability.compoundPoissonMeasure lam.toNNReal m := by
  rw [generalizedPoisson_def]
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [TauCeti.Probability.compoundPoissonMeasure_zero]
  · have hμ : (ENNReal.ofReal lam • m) Set.univ = ENNReal.ofReal lam := by
      simp [smul_apply, smul_eq_mul]
    have hreal : (ENNReal.ofReal lam • m).real Set.univ = lam := by
      rw [Measure.real_def, hμ, ENNReal.toReal_ofReal hlam]
    have hne0 : ENNReal.ofReal lam ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hpos
    rw [hreal, hμ, smul_smul, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_smul]

private lemma conv_smul_smul (c d : ℝ≥0∞) (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [MeasurableAdd₂ X] :
    Measure.conv (c • μ) (d • ν) = (c * d) • Measure.conv μ ν := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (d • ν) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hd.lt_top (measure_lt_top _ _)⟩
  have hprod_right : μ.prod (d • ν) = d • μ.prod ν := by
    calc
      μ.prod (d • ν) = ((d • ν).prod μ).map Prod.swap := Measure.prod_swap.symm
      _ = (d • (ν.prod μ)).map Prod.swap := by rw [Measure.prod_smul_left]
      _ = d • ((ν.prod μ).map Prod.swap) := Measure.map_smul d measurable_swap.aemeasurable
      _ = d • μ.prod ν := by rw [Measure.prod_swap]
  rw [Measure.conv, Measure.conv, Measure.prod_smul_left, hprod_right, smul_smul,
    Measure.map_smul _ measurable_add.aemeasurable]

private lemma convolutionPower_smul (c : ℝ≥0∞) (hc : c ≠ ⊤) (ρ : Measure X)
    [IsFiniteMeasure ρ] [MeasurableAdd₂ X] (n : ℕ) :
    (c • ρ).convolutionPower n = c ^ n • ρ.convolutionPower n := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.convolutionPower_zero, pow_zero, one_smul]
  | succ n ih =>
    have hc_pow : c ^ n ≠ ⊤ := ENNReal.pow_ne_top hc
    have : IsFiniteMeasure (ρ.convolutionPower n) := Measure.isFiniteMeasure_convolutionPower ρ n
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ, ih,
      conv_smul_smul (c ^ n) c hc_pow hc, pow_succ]

/-- Series expansion of `generalizedPoisson ρ` via `MeasureTheory.Measure.convolutionPower`. -/
theorem generalizedPoisson_eq_sum (ρ : Measure X) [IsFiniteMeasure ρ] [MeasurableAdd₂ X] :
    generalizedPoisson ρ =
      ENNReal.ofReal (Real.exp (-ρ.real Set.univ)) •
        Measure.sum fun k : ℕ ↦
          ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) • ρ.convolutionPower k := by
  rw [generalizedPoisson_def]
  by_cases hρ0 : ρ Set.univ = 0
  · have hρ_eq : ρ = 0 := Measure.measure_univ_eq_zero.mp hρ0
    have hreal : ρ.real Set.univ = 0 := by simp [Measure.real_def, hρ0]
    rw [hreal, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_smul,
      Real.toNNReal_zero, TauCeti.Probability.compoundPoissonMeasure_zero]
    symm
    refine Measure.ext fun s _ ↦ ?_
    rw [Measure.sum_apply _ (by measurability)]
    have hterm : ∀ k : ℕ,
        (ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) • ρ.convolutionPower k) s =
          if k = 0 then Measure.dirac (0 : X) s else 0 := by
      intro k
      cases k with
      | zero => simp [Measure.convolutionPower_zero]
      | succ k =>
        have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        have hconv0 : ρ.convolutionPower (k + 1) = 0 := by
          rw [Measure.convolutionPower_succ, hρ_eq, Measure.conv, Measure.prod_zero,
            Measure.map_zero]
        rw [smul_apply, hconv0, FunLike.coe_zero, Pi.zero_apply, smul_eq_mul, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    simp_rw [hterm, tsum_ite_eq]
  · set r : ℝ≥0 := (ρ.real Set.univ).toNNReal
    have hr_real : (r : ℝ) = ρ.real Set.univ := Real.coe_toNNReal _ measureReal_nonneg
    have hr_ofReal : ENNReal.ofReal (r : ℝ) = ρ Set.univ := by
      rw [hr_real, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ)]
    have hc_ne_top : (ρ Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hρ0
    rw [TauCeti.Probability.compoundPoissonMeasure_eq_sum]
    refine Measure.ext fun s hs ↦ ?_
    rw [smul_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, smul_eq_mul,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      convolutionPower_smul (ρ Set.univ)⁻¹ hc_ne_top ρ k, smul_apply, smul_eq_mul]
    have hcoef :
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ)) =
          ENNReal.ofReal (Real.exp (-ρ.real Set.univ)) *
            ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) * (ρ Set.univ) ^ k := by
      rw [div_eq_mul_inv, mul_assoc, hr_real,
        ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_mul (by positivity),
        ← hr_real, ENNReal.ofReal_pow (NNReal.coe_nonneg r), hr_ofReal, mul_comm (ρ Set.univ ^ k),
        mul_assoc]
    rw [hcoef, mul_assoc, mul_assoc, ← mul_assoc ((ρ Set.univ) ^ k), ← mul_pow,
      ENNReal.mul_inv_cancel hρ0 (measure_ne_top ρ Set.univ), one_pow, one_mul]

/-- The generalized Poisson distribution $\Pi_\rho$ of a finite measure $\rho$ is a probability
measure. -/
theorem generalizedPoisson_isProbabilityMeasure (ρ : Measure X) [IsFiniteMeasure ρ] :
    IsProbabilityMeasure (generalizedPoisson ρ) := by
  rw [generalizedPoisson_def]
  by_cases hρ0 : ρ Set.univ = 0
  · have hreal : ρ.real Set.univ = 0 := by simp [Measure.real_def, hρ0]
    rw [hreal, Real.toNNReal_zero, TauCeti.Probability.compoundPoissonMeasure_zero]
    infer_instance
  · have : IsProbabilityMeasure ((ρ Set.univ)⁻¹ • ρ) :=
      ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hρ0 (measure_ne_top ρ Set.univ)]⟩
    exact TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure _ _

end GeneralGroup

section MeasurableShiftNeg

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X]

@[simp]
theorem shiftMeasure_apply [MeasurableSub X] (μ : Measure X) (x : X) {s : Set X}
    (hs : MeasurableSet s) :
    shiftMeasure μ x s = μ ((fun z ↦ z - x) ⁻¹' s) :=
  Measure.map_apply (measurable_sub_const x) hs

instance instIsProbabilityMeasureShiftMeasure [MeasurableSub X] (μ : Measure X)
    [IsProbabilityMeasure μ] (x : X) :
    IsProbabilityMeasure (shiftMeasure μ x) where
  measure_univ := by
    rw [shiftMeasure_def, Measure.map_apply (measurable_sub_const x) MeasurableSet.univ]
    simp

@[simp]
theorem negMeasure_apply [MeasurableNeg X] (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    negMeasure μ s = μ (Neg.neg ⁻¹' s) :=
  Measure.map_apply measurable_neg hs

instance instIsProbabilityMeasureNegMeasure [MeasurableNeg X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (negMeasure μ) where
  measure_univ := by
    rw [negMeasure_def, Measure.map_apply measurable_neg MeasurableSet.univ]
    simp

end MeasurableShiftNeg

section GroupProperties

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X]

/-- Shifting a measure multiplies its characteristic function by $(y(-x))$. -/
theorem charFun_shiftMeasure (μ : Measure X) (x₀ : X) (y : AddChar X Circle) (hy : Continuous y) :
    charFun (shiftMeasure μ x₀) y = (y (-x₀) : ℂ) * charFun μ y := by
  have hmeas : StronglyMeasurable (fun z : X ↦ (y z : ℂ)) :=
    (continuous_subtype_val.comp hy).stronglyMeasurable
  rw [charFun_def, shiftMeasure_def, integral_map (measurable_sub_const x₀).aemeasurable
    hmeas.aestronglyMeasurable, charFun_def]
  have hpt : ∀ z : X, (y (z - x₀) : ℂ) = (y (-x₀) : ℂ) * (y z : ℂ) := by
    intro z
    rw [sub_eq_neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  simp_rw [hpt, integral_const_mul]

/-- Every shift $\mu_{x_0}$ is equivalent to $\mu$. -/
theorem areEquivalent_shiftMeasure (μ : Measure X) (x₀ : X) :
    AreEquivalent μ (shiftMeasure μ x₀) := by
  intro y hy
  rw [charFun_shiftMeasure μ x₀ y hy, norm_mul, Circle.norm_coe, one_mul]

/-- Central symmetry conjugates the characteristic function of $\mu$. -/
theorem charFun_negMeasure (μ : Measure X) (y : AddChar X Circle) (hy : Continuous y) :
    charFun (negMeasure μ) y = star (charFun μ y) := by
  have hmeas : StronglyMeasurable (fun z : X ↦ (y z : ℂ)) :=
    (continuous_subtype_val.comp hy).stronglyMeasurable
  rw [charFun_def, negMeasure_def, integral_map measurable_neg.aemeasurable
    hmeas.aestronglyMeasurable, charFun_def]
  have hpt : ∀ z : X, (y (-z) : ℂ) = starRingEnd ℂ (y z : ℂ) := by
    intro z
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv]
    exact Complex.inv_eq_conj (Circle.norm_coe (y z))
  simp_rw [hpt, integral_conj]
  rfl

/-- The centrally symmetric measure $\mu^-$ is equivalent to $\mu$. -/
theorem areEquivalent_negMeasure (μ : Measure X) :
    AreEquivalent μ (negMeasure μ) := by
  intro y hy
  rw [charFun_negMeasure μ y hy, norm_star]

/-- Every centrally symmetric shift $(\mu_{x_0})^-$ is equivalent to $\mu$. -/
theorem areEquivalent_shift_negMeasure (μ : Measure X) (x₀ : X) :
    AreEquivalent μ (negMeasure (shiftMeasure μ x₀)) :=
  (areEquivalent_shiftMeasure μ x₀).trans (areEquivalent_negMeasure _)

omit [IsTopologicalAddGroup X] in
/-- Characteristic function of the additive convolution $\mu * \nu$. -/
theorem charFun_conv (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [MeasurableAdd₂ X] (y : AddChar X Circle) (hy : Continuous y) :
    charFun (Measure.conv μ ν) y = charFun μ y * charFun ν y := by
  have hmeas : StronglyMeasurable (fun z : X ↦ (y z : ℂ)) :=
    (continuous_subtype_val.comp hy).stronglyMeasurable
  rw [charFun_def, Measure.conv, integral_map measurable_add.aemeasurable
    hmeas.aestronglyMeasurable]
  have hprod : Integrable (fun p : X × X ↦ (y (p.1 + p.2) : ℂ)) (μ.prod ν) := by
    refine Integrable.of_bound ((hmeas.comp_measurable measurable_add).aestronglyMeasurable) 1 ?_
    filter_upwards with p
    exact (Circle.norm_coe _).le
  rw [integral_prod _ hprod]
  have hpt : ∀ a b : X, (y (a + b) : ℂ) = (y a : ℂ) * (y b : ℂ) := by
    intro a b
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]
  simp_rw [hpt, integral_const_mul, integral_mul_const]
  rfl

omit [IsTopologicalAddGroup X] in
/-- Characteristic function of the $k$-fold convolution power $\rho^{*k}$. -/
theorem charFun_convolutionPower (ρ : Measure X) [IsFiniteMeasure ρ] [MeasurableAdd₂ X]
    [MeasurableSingletonClass X] (y : AddChar X Circle) (hy : Continuous y) (k : ℕ) :
    charFun (ρ.convolutionPower k) y = charFun ρ y ^ k := by
  induction k with
  | zero =>
    rw [Measure.convolutionPower_zero, charFun_def, integral_dirac, AddChar.map_zero_eq_one,
      Circle.coe_one, pow_zero]
  | succ k ih =>
    have hfin : IsFiniteMeasure (ρ.convolutionPower k) :=
      Measure.isFiniteMeasure_convolutionPower ρ k
    rw [Measure.convolutionPower_succ, charFun_conv (ρ.convolutionPower k) ρ y hy, ih, pow_succ]

end GroupProperties

section Z2PowDefs

/-- The elementary abelian $2$-group $\mathbb{Z}_2^l = (\mathbb{Z}/2\mathbb{Z})^l$. -/
abbrev Z2Pow (l : ℕ) := Fin l → ZMod 2

/-- The group $\mathbb{Z}_2^3 = (\mathbb{Z}/2\mathbb{Z})^3$. -/
abbrev Z2Cube := Z2Pow 3

/-- Canonical discrete topology on $\mathbb{Z}_2^l$ scoped to `Papers.arxiv_2212_05325`. -/
scoped instance instTopologicalSpaceZ2Pow {l : ℕ} : TopologicalSpace (Z2Pow l) := ⊥

/-- Discrete topology instance corresponding to `instTopologicalSpaceZ2Pow`. -/
scoped instance instDiscreteTopologyZ2Pow {l : ℕ} : DiscreteTopology (Z2Pow l) := ⟨rfl⟩

/-- Standard enumeration $x_0 = (0, 0, 0)$ of $\mathbb{Z}_2^3$. -/
@[expose] def x₀ : Z2Cube := ![0, 0, 0]

/-- Standard enumeration $x_1 = (1, 0, 0)$ of $\mathbb{Z}_2^3$. -/
@[expose] def x₁ : Z2Cube := ![1, 0, 0]

/-- Standard enumeration $x_2 = (0, 1, 0)$ of $\mathbb{Z}_2^3$. -/
@[expose] def x₂ : Z2Cube := ![0, 1, 0]

/-- Standard enumeration $x_3 = (0, 0, 1)$ of $\mathbb{Z}_2^3$. -/
@[expose] def x₃ : Z2Cube := ![0, 0, 1]

/-- Standard enumeration $x_4 = (1, 1, 0)$ of $\mathbb{Z}_2^3$. -/
@[expose] def x₄ : Z2Cube := ![1, 1, 0]

/-- Standard enumeration $x_5 = (1, 0, 1)$ of $\mathbb{Z}_2^3$. -/
@[expose] def x₅ : Z2Cube := ![1, 0, 1]

/-- Standard enumeration $x_6 = (0, 1, 1)$ of $\mathbb{Z}_2^3$. -/
@[expose] def x₆ : Z2Cube := ![0, 1, 1]

/-- Standard enumeration $x_7 = (1, 1, 1)$ of $\mathbb{Z}_2^3$. -/
@[expose] def x₇ : Z2Cube := ![1, 1, 1]

/-- Indexed enumeration $i \mapsto x_i$ for $i \in \mathrm{Fin}\ 8$. -/
@[expose] def cubeElem : Fin 8 → Z2Cube
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | 4 => x₄
  | 5 => x₅
  | 6 => x₆
  | 7 => x₇

/-- Real-valued character sign $(-1)^{\sum_i x_i y_i} \in \{1, -1\}$ on $\mathbb{Z}_2^l$. -/
@[expose] def z2Sign {l : ℕ} (x y : Z2Pow l) : ℝ :=
  if ∑ i : Fin l, x i * y i = 0 then 1 else -1

lemma z2Sign_def {l : ℕ} (x y : Z2Pow l) :
    z2Sign x y = if ∑ i : Fin l, x i * y i = 0 then 1 else -1 :=
  rfl

/-- Circle-valued additive character $(x, y) = (-1)^{\sum_i x_i y_i}$ on $\mathbb{Z}_2^l$. -/
noncomputable def z2CircleChar {l : ℕ} (y : Z2Pow l) : AddChar (Z2Pow l) Circle where
  toFun x := if ∑ i : Fin l, x i * y i = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hsum : ∑ i : Fin l, (a + b) i * y i =
        (∑ i : Fin l, a i * y i) + (∑ i : Fin l, b i * y i) := by
      simp [add_mul, Finset.sum_add_distrib]
    rw [hsum]
    ext
    rw [Circle.coe_mul, apply_ite (fun z : Circle ↦ (z : ℂ)),
      apply_ite (fun z : Circle ↦ (z : ℂ)), apply_ite (fun z : Circle ↦ (z : ℂ)),
      Circle.coe_one, Circle.coe_neg, Circle.coe_one]
    generalize ∑ i : Fin l, a i * y i = u
    generalize ∑ i : Fin l, b i * y i = v
    fin_cases u <;> fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      split_ifs <;> first | contradiction | norm_num

@[simp]
lemma z2CircleChar_coe_apply {l : ℕ} (x y : Z2Pow l) :
    ((z2CircleChar y x : Circle) : ℂ) = (z2Sign x y : ℂ) := by
  dsimp [z2CircleChar, z2Sign]
  rw [AddChar.coe_mk, apply_ite (fun z : Circle ↦ (z : ℂ)), Circle.coe_one, Circle.coe_neg,
    Circle.coe_one]
  split_ifs <;> simp

lemma z2CircleChar_apply {l : ℕ} (x y : Z2Pow l) :
    z2CircleChar y x = if ∑ i : Fin l, x i * y i = 0 then 1 else -1 := by
  rw [z2CircleChar, AddChar.coe_mk]

private lemma addChar_zmod_two_eq (a b : ZMod 2) :
    AddChar.zmod 2 b a = if a * b = 0 then (1 : Circle) else -1 := by
  have hz : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
  · simp [AddChar.zmod_zero]
  · simp [AddChar.map_zero_eq_one]
  · simp [AddChar.zmod_zero]
  · have hcast : AddChar.zmod 2 (1 : ZMod 2) (1 : ZMod 2) =
        AddChar.zmod 2 ((1 : ℤ) : ZMod 2) ((1 : ℤ) : ZMod 2) := by norm_num
    rw [hcast, AddChar.zmod_intCast]
    have hne : ((1 : ZMod 2) * (1 : ZMod 2)) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    ext
    simp only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one, Int.cast_one]
    rw [show (2 : ℝ) * Real.pi * (1 * 1 / ((2 : ℕ) : ℝ)) = Real.pi by ring,
      Complex.exp_pi_mul_I]

/-- Decomposition of `z2CircleChar` as a coordinatewise product of canonical Mathlib
`AddChar.zmod 2` characters. -/
theorem z2CircleChar_eq_prod_zmod {l : ℕ} (x y : Z2Pow l) :
    z2CircleChar y x = ∏ i : Fin l, AddChar.zmod 2 (y i) (x i) := by
  simp_rw [addChar_zmod_two_eq]
  change (if ∑ i : Fin l, x i * y i = 0 then (1 : Circle) else -1) =
    ∏ i ∈ Finset.univ, if x i * y i = 0 then (1 : Circle) else -1
  symm
  have hz : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  induction (Finset.univ : Finset (Fin l)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    rcases hz (x a * y a) with hu | hu <;>
      rcases hz (∑ i ∈ s, x i * y i) with hv | hv <;>
      simp [hu, hv, h11, h10]

/-- Real-valued Walsh-Hadamard characteristic function $\widehat{\mu}(y) = \sum_x \mu(\{x\})
(x, y)$ of a measure $\mu$ on $\mathbb{Z}_2^l$. -/
noncomputable def walshCharFun {l : ℕ} (μ : Measure (Z2Pow l)) (y : Z2Pow l) : ℝ :=
  ∑ x : Z2Pow l, μ.real {x} * z2Sign x y

lemma walshCharFun_def {l : ℕ} (μ : Measure (Z2Pow l)) (y : Z2Pow l) :
    walshCharFun μ y = ∑ x : Z2Pow l, μ.real {x} * z2Sign x y := by
  rw [walshCharFun]

/-- Finite carrier set of an additive subgroup of $\mathbb{Z}_2^3$. -/
noncomputable def subgroupCarrier (K : AddSubgroup Z2Cube) : Finset Z2Cube := by
  classical exact Finset.univ.filter fun x ↦ x ∈ K

@[simp]
lemma mem_subgroupCarrier_iff (K : AddSubgroup Z2Cube) (x : Z2Cube) :
    x ∈ subgroupCarrier K ↔ x ∈ K := by
  simp [subgroupCarrier]

/-- The family $\mathfrak{A}_1$ of subgroups of $\mathbb{Z}_2^3$ isomorphic to $\mathbb{Z}_2$
(equivalently, of cardinality $2$). -/
noncomputable def A1 : Finset (AddSubgroup Z2Cube) := by
  classical exact Finset.univ.filter fun H : AddSubgroup Z2Cube ↦ (subgroupCarrier H).card = 2

@[simp]
lemma mem_A1_iff_card (H : AddSubgroup Z2Cube) :
    H ∈ A1 ↔ (subgroupCarrier H).card = 2 := by
  simp [A1]

/-- The family $\mathfrak{A}_2$ of subgroups of $\mathbb{Z}_2^3$ isomorphic to $\mathbb{Z}_2^2$
(equivalently, of cardinality $4$). -/
noncomputable def A2 : Finset (AddSubgroup Z2Cube) := by
  classical exact Finset.univ.filter fun K : AddSubgroup Z2Cube ↦ (subgroupCarrier K).card = 4

@[simp]
lemma mem_A2_iff_card (K : AddSubgroup Z2Cube) :
    K ∈ A2 ↔ (subgroupCarrier K).card = 4 := by
  simp [A2]

/-- The nontrivial coset $\overline{K} = \mathbb{Z}_2^3 \setminus K$ of a subgroup
$K \in \mathfrak{A}_2$. -/
noncomputable def cosetCompl (K : AddSubgroup Z2Cube) : Finset Z2Cube := by
  classical exact Finset.univ.filter fun x : Z2Cube ↦ x ∉ K

@[simp]
lemma mem_cosetCompl_iff (K : AddSubgroup Z2Cube) (x : Z2Cube) :
    x ∈ cosetCompl K ↔ x ∉ K := by
  simp [cosetCompl]

lemma card_subgroupCarrier_add_cosetCompl (K : AddSubgroup Z2Cube) :
    (subgroupCarrier K).card + (cosetCompl K).card = Fintype.card Z2Cube := by
  classical
  rw [subgroupCarrier, cosetCompl]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : Z2Cube ↦ x ∈ K)

/-- Point mass $a_i = \mu(\{x_i\})$ of a measure $\mu$ on $\mathbb{Z}_2^3$. -/
noncomputable def mass (μ : Measure Z2Cube) (i : Fin 8) : ℝ :=
  μ.real {cubeElem i}

lemma mass_def (μ : Measure Z2Cube) (i : Fin 8) :
    mass μ i = μ.real {cubeElem i} := by
  rw [mass]

/-- Maximum point mass $a_{\max} = \max \{a_i : i = 0, \ldots, 7\}$. -/
noncomputable def maxMass (μ : Measure Z2Cube) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 8 ↦ mass μ i)

lemma maxMass_def (μ : Measure Z2Cube) :
    maxMass μ = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 8 ↦ mass μ i) := by
  rw [maxMass]

/-- Maximum point mass $u(E) = \max\{\mu(\{x\}) : x \in E\}$ on a subset $E \subseteq
\mathbb{Z}_2^3$, defaulting to $0$ when $E$ is empty. -/
noncomputable def setMaxMass (μ : Measure Z2Cube) (E : Finset Z2Cube) : ℝ :=
  if hE : E.Nonempty then E.sup' hE (fun x ↦ μ.real {x}) else 0

lemma setMaxMass_def (μ : Measure Z2Cube) (E : Finset Z2Cube) :
    setMaxMass μ E = if hE : E.Nonempty then E.sup' hE (fun x ↦ μ.real {x}) else 0 := by
  rw [setMaxMass]

lemma setMaxMass_of_nonempty (μ : Measure Z2Cube) {E : Finset Z2Cube} (hE : E.Nonempty) :
    setMaxMass μ E = E.sup' hE (fun x ↦ μ.real {x}) :=
  dite_eq_left hE

/-- Minimum point mass $v(E) = \min\{\mu(\{x\}) : x \in E\}$ on a subset $E \subseteq
\mathbb{Z}_2^3$, defaulting to $0$ when $E$ is empty. -/
noncomputable def setMinMass (μ : Measure Z2Cube) (E : Finset Z2Cube) : ℝ :=
  if hE : E.Nonempty then E.inf' hE (fun x ↦ μ.real {x}) else 0

lemma setMinMass_def (μ : Measure Z2Cube) (E : Finset Z2Cube) :
    setMinMass μ E = if hE : E.Nonempty then E.inf' hE (fun x ↦ μ.real {x}) else 0 := by
  rw [setMinMass]

lemma setMinMass_of_nonempty (μ : Measure Z2Cube) {E : Finset Z2Cube} (hE : E.Nonempty) :
    setMinMass μ E = E.inf' hE (fun x ↦ μ.real {x}) :=
  dite_eq_left hE

/-- Condition $\mu \in U(E)$, meaning $2 u(E) > \mu(E)$. -/
def InU (μ : Measure Z2Cube) (E : Finset Z2Cube) : Prop :=
  2 * setMaxMass μ E > μ.real (E : Set Z2Cube)

lemma inU_iff (μ : Measure Z2Cube) (E : Finset Z2Cube) :
    InU μ E ↔ 2 * setMaxMass μ E > μ.real (E : Set Z2Cube) :=
  Iff.rfl

/-- Condition $\mu \in V(E)$, meaning $1/2 + 2 v(E) < \mu(E)$. -/
def InV (μ : Measure Z2Cube) (E : Finset Z2Cube) : Prop :=
  1 / 2 + 2 * setMinMass μ E < μ.real (E : Set Z2Cube)

lemma inV_iff (μ : Measure Z2Cube) (E : Finset Z2Cube) :
    InV μ E ↔ 1 / 2 + 2 * setMinMass μ E < μ.real (E : Set Z2Cube) :=
  Iff.rfl

/-- Condition $\mu \in W(H, K)$ for $H \in \mathfrak{A}_1$ and $K \in \mathfrak{A}_2$ with
$H \cap K = \{0\}$: for the unique nonzero $g \in H$ and every nonzero $s \in K$,
$\mu(\{0, g + s\}) = \mu(\{g, s\})$. -/
def InW (μ : Measure Z2Cube) (H K : AddSubgroup Z2Cube) : Prop :=
  ∃ g ∈ H, g ≠ 0 ∧ ∀ s ∈ K, s ≠ 0 →
    μ.real ({0, g + s} : Set Z2Cube) = μ.real ({g, s} : Set Z2Cube)

lemma inW_iff (μ : Measure Z2Cube) (H K : AddSubgroup Z2Cube) :
    InW μ H K ↔ ∃ g ∈ H, g ≠ 0 ∧ ∀ s ∈ K, s ≠ 0 →
      μ.real ({0, g + s} : Set Z2Cube) = μ.real ({g, s} : Set Z2Cube) :=
  Iff.rfl

/-- Condition I.1: for $X_1 \in \mathfrak{A}_1$ and $X_2 \in \mathfrak{A}_2$ with
$X_1 \cap X_2 = \{0\}$, the projection of $\mu$ onto $X_2$ parallel to $X_1$ equals the
normalized Haar measure $m_{X_2}$ (assigning mass $1/4$ to each coset $y + X_1$ for
$y \in X_2$). -/
def CondI1 (μ : Measure Z2Cube) (X₁ X₂ : AddSubgroup Z2Cube) : Prop :=
  ∀ y ∈ X₂, μ.real ((fun x ↦ y + x) '' (X₁ : Set Z2Cube)) = 1 / 4

/-- Condition I.2(a) / II.4(a): the projection of $\mu$ onto $X_1$ parallel to $X_2$ equals the
normalized Haar measure $m_{X_1}$ (assigning mass $1/2$ to each coset $g + X_2$ for
$g \in X_1$). -/
def CondProjX1Haar (μ : Measure Z2Cube) (X₁ X₂ : AddSubgroup Z2Cube) : Prop :=
  ∀ g ∈ X₁, μ.real ((fun x ↦ g + x) '' (X₂ : Set Z2Cube)) = 1 / 2

/-- Condition I.2(b): the sum of the masses of some two elements of $X_2$ equals the sum of the
masses of the other two elements of $X_2$. -/
def CondI2b (μ : Measure Z2Cube) (X₂ : AddSubgroup Z2Cube) : Prop :=
  ∃ E : Finset Z2Cube, (∀ x ∈ E, x ∈ X₂) ∧ E.card = 2 ∧
    μ.real (E : Set Z2Cube) = μ.real (subgroupCarrier X₂ \ E : Set Z2Cube)

/-- Condition I.2(c): among the four subgroups $K^{(1)}, K^{(2)}, K^{(3)}, K^{(4)} \in
\mathfrak{A}_2$ disjoint from $X_1$, there is $K_0$ with $\mu \in U(K_0)$ such that for every
other such $K$, $u(\overline{K}) = \mu(\{z\})$ where $z \in \overline{K}$ satisfies
$z \notin X_1$ and $z \notin K_0$. -/
def CondI2c (μ : Measure Z2Cube) (X₁ : AddSubgroup Z2Cube) : Prop :=
  ∃ K₀ ∈ A2, Disjoint X₁ K₀ ∧ InU μ (subgroupCarrier K₀) ∧
    ∀ K ∈ A2, Disjoint X₁ K → K ≠ K₀ →
      ∃ z ∈ cosetCompl K, z ∉ X₁ ∧ z ∉ K₀ ∧ setMaxMass μ (cosetCompl K) = μ.real {z}

/-- Condition II.1: for every $K \in \mathfrak{A}_2$, ($\mu \in U(K) \vee \mu \in U(\overline{K})$)
and ($\mu \in V(K) \vee \mu \in V(\overline{K})$). -/
def CondII1 (μ : Measure Z2Cube) : Prop :=
  ∀ K ∈ A2,
    (InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K)) ∧
      (InV μ (subgroupCarrier K) ∨ InV μ (cosetCompl K))

/-- Condition II.2: there is $K \in \mathfrak{A}_2$ not containing $X_1$ with $\mu \in W(X_1, K)$,
and for every $K \in \mathfrak{A}_2$ not containing $X_1$,
$\mu \in U(K) \vee \mu \in U(\overline{K})$. -/
def CondII2 (μ : Measure Z2Cube) (X₁ : AddSubgroup Z2Cube) : Prop :=
  (∃ K ∈ A2, ¬(X₁ ≤ K) ∧ InW μ X₁ K) ∧
    (∀ K ∈ A2, ¬(X₁ ≤ K) → InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K))

/-- Condition II.3: there is a $2$-point subset $E \subset X_2$ such that $\mu(g + E) =
\mu(g + (X_2 \setminus E))$ for both $g \in X_1$, and $\mu \in U(K) \vee \mu \in U(\overline{K})$
for every $K \in \mathfrak{A}_2$ with $K \neq X_2$. -/
def CondII3 (μ : Measure Z2Cube) (X₁ X₂ : AddSubgroup Z2Cube) : Prop :=
  (∃ E : Finset Z2Cube, (∀ x ∈ E, x ∈ X₂) ∧ E.card = 2 ∧
    ∀ g ∈ X₁,
      μ.real (E.image (fun x ↦ g + x) : Set Z2Cube) =
        μ.real ((subgroupCarrier X₂ \ E).image (fun x ↦ g + x) : Set Z2Cube)) ∧
  (∀ K ∈ A2, K ≠ X₂ → InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K))

/-- Condition II.4: the projection of $\mu$ onto $X_1$ parallel to $X_2$ equals $m_{X_1}$,
$\mu \in V(K) \vee \mu \in V(\overline{K})$ for every $K \in \mathfrak{A}_2$ with $K \neq X_2$,
and $\mu \in U(K) \vee \mu \in U(\overline{K})$ for every $K \in \mathfrak{A}_2$. -/
def CondII4 (μ : Measure Z2Cube) (X₁ X₂ : AddSubgroup Z2Cube) : Prop :=
  CondProjX1Haar μ X₁ X₂ ∧
    (∀ K ∈ A2, K ≠ X₂ → InV μ (subgroupCarrier K) ∨ InV μ (cosetCompl K)) ∧
    (∀ K ∈ A2, InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K))

/-- The combined characterizing condition of the main theorem for $\mu \in M^1(\mathbb{Z}_2^3)$. -/
def SatisfiesMainConditions (μ : Measure Z2Cube) : Prop :=
  ∃ X₁ ∈ A1, ∃ X₂ ∈ A2, Disjoint X₁ X₂ ∧
    ((maxMass μ ≤ 1 / 4 ∧ CondI1 μ X₁ X₂ ∧
        (CondProjX1Haar μ X₁ X₂ ∨ CondI2b μ X₂ ∨ CondI2c μ X₁)) ∨
     (maxMass μ > 1 / 4 ∧
        (CondII1 μ ∨ CondII2 μ X₁ ∨ CondII3 μ X₁ X₂ ∨ CondII4 μ X₁ X₂)))

/-- Definitional equality $x_0 = (0, 0, 0)$. -/
lemma x₀_def : x₀ = ![0, 0, 0] := rfl
/-- Definitional equality $x_1 = (1, 0, 0)$. -/
lemma x₁_def : x₁ = ![1, 0, 0] := rfl
/-- Definitional equality $x_2 = (0, 1, 0)$. -/
lemma x₂_def : x₂ = ![0, 1, 0] := rfl
/-- Definitional equality $x_3 = (0, 0, 1)$. -/
lemma x₃_def : x₃ = ![0, 0, 1] := rfl
/-- Definitional equality $x_4 = (1, 1, 0)$. -/
lemma x₄_def : x₄ = ![1, 1, 0] := rfl
/-- Definitional equality $x_5 = (1, 0, 1)$. -/
lemma x₅_def : x₅ = ![1, 0, 1] := rfl
/-- Definitional equality $x_6 = (0, 1, 1)$. -/
lemma x₆_def : x₆ = ![0, 1, 1] := rfl
/-- Definitional equality $x_7 = (1, 1, 1)$. -/
lemma x₇_def : x₇ = ![1, 1, 1] := rfl

lemma cubeElem_def (i : Fin 8) :
    cubeElem i =
      match i with
      | 0 => x₀
      | 1 => x₁
      | 2 => x₂
      | 3 => x₃
      | 4 => x₄
      | 5 => x₅
      | 6 => x₆
      | 7 => x₇ :=
  rfl

lemma sum_subgroupCarrier_add_cosetCompl_fun (K : AddSubgroup Z2Cube) (f : Z2Cube → ℝ) :
    (∑ x ∈ subgroupCarrier K, f x) + ∑ x ∈ cosetCompl K, f x = ∑ x : Z2Cube, f x := by
  classical
  rw [subgroupCarrier, cosetCompl]
  exact Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun x : Z2Cube ↦ x ∈ K) f

lemma condI1_iff (μ : Measure Z2Cube) (X₁ X₂ : AddSubgroup Z2Cube) :
    CondI1 μ X₁ X₂ ↔
      ∀ y ∈ X₂, μ.real ((fun x ↦ y + x) '' (X₁ : Set Z2Cube)) = 1 / 4 :=
  Iff.rfl

lemma condProjX1Haar_iff (μ : Measure Z2Cube) (X₁ X₂ : AddSubgroup Z2Cube) :
    CondProjX1Haar μ X₁ X₂ ↔
      ∀ g ∈ X₁, μ.real ((fun x ↦ g + x) '' (X₂ : Set Z2Cube)) = 1 / 2 :=
  Iff.rfl

lemma condI2b_iff (μ : Measure Z2Cube) (X₂ : AddSubgroup Z2Cube) :
    CondI2b μ X₂ ↔
      ∃ E : Finset Z2Cube, (∀ x ∈ E, x ∈ X₂) ∧ E.card = 2 ∧
        μ.real (E : Set Z2Cube) = μ.real (subgroupCarrier X₂ \ E : Set Z2Cube) :=
  Iff.rfl

lemma condI2c_iff (μ : Measure Z2Cube) (X₁ : AddSubgroup Z2Cube) :
    CondI2c μ X₁ ↔
      ∃ K₀ ∈ A2, Disjoint X₁ K₀ ∧ InU μ (subgroupCarrier K₀) ∧
        ∀ K ∈ A2, Disjoint X₁ K → K ≠ K₀ →
          ∃ z ∈ cosetCompl K, z ∉ X₁ ∧ z ∉ K₀ ∧ setMaxMass μ (cosetCompl K) = μ.real {z} :=
  Iff.rfl

lemma condII1_iff (μ : Measure Z2Cube) :
    CondII1 μ ↔
      ∀ K ∈ A2,
        (InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K)) ∧
          (InV μ (subgroupCarrier K) ∨ InV μ (cosetCompl K)) :=
  Iff.rfl

lemma condII2_iff (μ : Measure Z2Cube) (X₁ : AddSubgroup Z2Cube) :
    CondII2 μ X₁ ↔
      (∃ K ∈ A2, ¬(X₁ ≤ K) ∧ InW μ X₁ K) ∧
        (∀ K ∈ A2, ¬(X₁ ≤ K) → InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K)) :=
  Iff.rfl

lemma condII3_iff (μ : Measure Z2Cube) (X₁ X₂ : AddSubgroup Z2Cube) :
    CondII3 μ X₁ X₂ ↔
      (∃ E : Finset Z2Cube, (∀ x ∈ E, x ∈ X₂) ∧ E.card = 2 ∧
        ∀ g ∈ X₁,
          μ.real (E.image (fun x ↦ g + x) : Set Z2Cube) =
            μ.real ((subgroupCarrier X₂ \ E).image (fun x ↦ g + x) : Set Z2Cube)) ∧
      (∀ K ∈ A2, K ≠ X₂ → InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K)) :=
  Iff.rfl

lemma condII4_iff (μ : Measure Z2Cube) (X₁ X₂ : AddSubgroup Z2Cube) :
    CondII4 μ X₁ X₂ ↔
      CondProjX1Haar μ X₁ X₂ ∧
        (∀ K ∈ A2, K ≠ X₂ → InV μ (subgroupCarrier K) ∨ InV μ (cosetCompl K)) ∧
        (∀ K ∈ A2, InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K)) :=
  Iff.rfl

lemma satisfiesMainConditions_iff (μ : Measure Z2Cube) :
    SatisfiesMainConditions μ ↔
      ∃ X₁ ∈ A1, ∃ X₂ ∈ A2, Disjoint X₁ X₂ ∧
        ((maxMass μ ≤ 1 / 4 ∧ CondI1 μ X₁ X₂ ∧
            (CondProjX1Haar μ X₁ X₂ ∨ CondI2b μ X₂ ∨ CondI2c μ X₁)) ∨
         (maxMass μ > 1 / 4 ∧
            (CondII1 μ ∨ CondII2 μ X₁ ∨ CondII3 μ X₁ X₂ ∨ CondII4 μ X₁ X₂))) :=
  Iff.rfl

end Z2PowDefs

end Papers.arxiv_2212_05325
