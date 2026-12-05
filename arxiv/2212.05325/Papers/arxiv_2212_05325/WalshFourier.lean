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

public import Papers.arxiv_2212_05325.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Character Classification and Walsh-Hadamard Fourier Inversion on $\mathbb{Z}_2^l$

This module formalizes the classification of circle-valued additive characters on $\mathbb{Z}_2^l$,
the equivalence between complex characteristic functions and the real Walsh-Hadamard transform,
Walsh-Hadamard orthogonality and inversion, the characteristic function of generalized Poisson
distributions, the explicit $8$-point coordinate expansion on $\mathbb{Z}_2^3$, and the
`cubeMeasure` finitely supported probability-measure API.

## Main declarations

* `walshCharFun_eq_charFun`, `exists_z2CircleChar_eq`, `areEquivalent_z2Pow_iff`,
  `hasTrivialEquivalenceClass_z2Pow_iff`: character classification and equivalence on
  $\mathbb{Z}_2^l$.
* `sum_z2Sign_eq`, `walsh_inversion_z2Pow`, `measure_eq_of_walshCharFun_eq`,
  `shiftMeasure_z2Pow_singleton`, `walshCharFun_shiftMeasure`: Walsh-Hadamard orthogonality,
  Fourier inversion, uniqueness, and shifts on $\mathbb{Z}_2^l$.
* `charFun_generalizedPoisson`, `charFun_generalizedPoisson_z2Pow`,
  `walshCharFun_generalizedPoisson`: characteristic function of generalized Poisson measures.
* `cubeIndex`, `cubeElemEquiv`, `sum_z2Cube_eq_sum_fin8`, `walshCharFun_z2Cube_eq`,
  `walshCharFun_z2Cube_eval`: explicit $8$-coordinate Walsh-Hadamard expansion (`eq4`) on
  $\mathbb{Z}_2^3$.
* `cubeMeasure`, `cubeMeasure_def`, `instIsProbabilityMeasureCubeMeasure`, `cubeMeasure_mass`,
  `cubeMeasure_real_singleton`, `cubeMeasure_real_finset`, `cubeMeasure_real_image_finset`,
  `inU_of_mem`, `not_inU_of_forall`, `inV_of_mem`, `maxMass_le_of_forall`, `lt_maxMass_of_mem`:
  finitely supported probability measure constructor and mass inequalities on $\mathbb{Z}_2^3$.

## Source correspondence

* `main.tex`, Section 1 (lines 111–115), Section 2 (`eq4`,
  lines 220–223), and Section 5 (lines 897–920).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory
open scoped ENNReal

section Z2PowFourier

/-- Every element of $\mathbb{Z}_2^l$ is its own additive inverse. -/
@[simp]
theorem z2Pow_neg_eq_self {l : ℕ} (x : Z2Pow l) : -x = x := by
  funext i
  simp only [Pi.neg_apply]
  generalize x i = b
  fin_cases b <;> rfl

/-- Subtraction coincides with addition in $\mathbb{Z}_2^l$. -/
theorem z2Pow_sub_eq_add {l : ℕ} (x y : Z2Pow l) : x - y = x + y := by
  rw [sub_eq_add_neg, z2Pow_neg_eq_self]

/-- Every element of $\mathbb{Z}_2^l$ has order dividing $2$. -/
@[simp]
theorem z2Pow_add_self {l : ℕ} (x : Z2Pow l) : x + x = 0 := by
  conv_lhs => arg 1; rw [← z2Pow_neg_eq_self x]
  exact neg_add_cancel x

/-- Adding $x$ twice cancels on the left in $\mathbb{Z}_2^l$. -/
@[simp]
theorem z2Pow_add_cancel_left {l : ℕ} (x y : Z2Pow l) : x + (x + y) = y := by
  rw [← add_assoc, z2Pow_add_self, zero_add]

/-- Adding $x$ twice cancels on the right in $\mathbb{Z}_2^l$. -/
@[simp]
theorem z2Pow_add_cancel_right {l : ℕ} (x y : Z2Pow l) : x + y + y = x := by
  rw [add_assoc, z2Pow_add_self, add_zero]

/-- Character signs take values in $\{1, -1\}$. -/
theorem z2Sign_eq_one_or_neg_one {l : ℕ} (x y : Z2Pow l) :
    z2Sign x y = 1 ∨ z2Sign x y = -1 := by
  rw [z2Sign_def]
  split_ifs <;> simp

/-- Squaring a character sign gives $1$. -/
@[simp]
theorem z2Sign_self_mul {l : ℕ} (x y : Z2Pow l) : z2Sign x y * z2Sign x y = 1 := by
  rcases z2Sign_eq_one_or_neg_one x y with h | h <;> rw [h] <;> norm_num

/-- Every character sign has absolute value $1$. -/
@[simp]
theorem abs_z2Sign {l : ℕ} (x y : Z2Pow l) : |z2Sign x y| = 1 := by
  rcases z2Sign_eq_one_or_neg_one x y with h | h <;> rw [h] <;> norm_num

/-- Symmetry $(x, y) = (y, x)$ of the bilinear pairing on $\mathbb{Z}_2^l$. -/
theorem z2Sign_comm {l : ℕ} (x y : Z2Pow l) : z2Sign x y = z2Sign y x := by
  rw [z2Sign_def, z2Sign_def]
  have hsum : ∑ i : Fin l, x i * y i = ∑ i : Fin l, y i * x i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum]

/-- Pairing with $0$ on the left gives $1$. -/
@[simp]
theorem z2Sign_zero_left {l : ℕ} (y : Z2Pow l) : z2Sign 0 y = 1 := by
  rw [z2Sign_def]
  simp

/-- Pairing with $0$ on the right gives $1$. -/
@[simp]
theorem z2Sign_zero_right {l : ℕ} (x : Z2Pow l) : z2Sign x 0 = 1 := by
  rw [z2Sign_comm, z2Sign_zero_left]

/-- Multiplicativity $(x_1 + x_2, y) = (x_1, y)(x_2, y)$ in the first argument. -/
theorem z2Sign_add_left {l : ℕ} (x₁ x₂ y : Z2Pow l) :
    z2Sign (x₁ + x₂) y = z2Sign x₁ y * z2Sign x₂ y := by
  rw [z2Sign_def, z2Sign_def, z2Sign_def]
  have hsum : ∑ i : Fin l, (x₁ + x₂) i * y i =
      (∑ i : Fin l, x₁ i * y i) + (∑ i : Fin l, x₂ i * y i) := by
    simp [add_mul, Finset.sum_add_distrib]
  rw [hsum]
  generalize ∑ i : Fin l, x₁ i * y i = u
  generalize ∑ i : Fin l, x₂ i * y i = v
  fin_cases u <;> fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    split_ifs <;> first | contradiction | norm_num

/-- Multiplicativity $(x, y_1 + y_2) = (x, y_1)(x, y_2)$ in the second argument. -/
theorem z2Sign_add_right {l : ℕ} (x y₁ y₂ : Z2Pow l) :
    z2Sign x (y₁ + y₂) = z2Sign x y₁ * z2Sign x y₂ := by
  rw [z2Sign_comm, z2Sign_add_left, z2Sign_comm x y₁, z2Sign_comm x y₂]

/-- The circle-valued characteristic function on $\mathbb{Z}_2^l$ agrees with the real
Walsh-Hadamard transform `walshCharFun`. -/
theorem walshCharFun_eq_charFun {l : ℕ} (μ : Measure (Z2Pow l)) [IsFiniteMeasure μ]
    (y : Z2Pow l) :
    charFun μ (z2CircleChar y) = (walshCharFun μ y : ℂ) := by
  have hint : Integrable (fun x : Z2Pow l ↦ ((z2CircleChar y x : Circle) : ℂ)) μ :=
    Integrable.of_finite
  rw [charFun_def, integral_fintype hint, walshCharFun_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [z2CircleChar_coe_apply, Complex.real_smul, Complex.ofReal_mul]

private lemma addChar_sum_eq_prod {l : ℕ} (φ : AddChar (Z2Pow l) Circle)
    (s : Finset (Fin l)) (g : Fin l → Z2Pow l) :
    φ (∑ i ∈ s, g i) = ∏ i ∈ s, φ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Every circle-valued additive character on $\mathbb{Z}_2^l$ is of the form
`z2CircleChar y` for some $y \in \mathbb{Z}_2^l$. -/
theorem exists_z2CircleChar_eq {l : ℕ} (ψ : AddChar (Z2Pow l) Circle) :
    ∃ y : Z2Pow l, ψ = z2CircleChar y := by
  classical
  let e : Fin l → Z2Pow l := fun i ↦ Pi.single (M := fun _ : Fin l ↦ ZMod 2) i 1
  let y : Z2Pow l := fun i ↦ if ψ (e i) = 1 then 0 else 1
  refine ⟨y, ?_⟩
  ext x
  have hbasis : ∀ i : Fin l, ψ (e i) = z2CircleChar y (e i) := by
    intro i
    have hsq : (ψ (e i) : ℂ) ^ 2 = 1 := by
      rw [sq, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      have h2 : e i + e i = 0 := z2Pow_add_self (e i)
      rw [h2, AddChar.map_zero_eq_one, Circle.coe_one]
    have hpm : ψ (e i) = 1 ∨ ψ (e i) = -1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | h2
      · left; exact Subtype.ext h1
      · right; apply Subtype.ext; rw [h2, Circle.coe_neg, Circle.coe_one]
    have hsum_single : ∑ j : Fin l, e i j * y j = y i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [z2CircleChar_apply, hsum_single]
    dsimp only [y]
    rcases hpm with h1 | h2
    · simp [h1]
    · have hne : (-1 : Circle) ≠ 1 := by
        intro heq
        have := congrArg (fun z : Circle ↦ (z : ℂ)) heq
        rw [Circle.coe_neg] at this
        norm_num at this
      simp [h2, hne]
  have hx : x = ∑ i : Fin l, Pi.single (M := fun _ : Fin l ↦ ZMod 2) i (x i) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hx, addChar_sum_eq_prod, addChar_sum_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i = 0
  · have h0 : Pi.single (M := fun _ : Fin l ↦ ZMod 2) i (x i) = 0 := by
      funext j
      simp [Pi.single_apply, hxi]
    rw [h0, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
  · have h1 : x i = 1 := by
      generalize h : x i = b at hxi ⊢
      fin_cases b
      · exact absurd rfl hxi
      · rfl
    rw [h1]
    exact hbasis i

/-- Two finite measures on $\mathbb{Z}_2^l$ are equivalent if and only if their Walsh-Hadamard
characteristic functions have equal absolute value at every $y \in \mathbb{Z}_2^l$. -/
theorem areEquivalent_z2Pow_iff {l : ℕ} [TopologicalSpace (Z2Pow l)]
    [DiscreteTopology (Z2Pow l)] (μ ν : Measure (Z2Pow l))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    AreEquivalent μ ν ↔ ∀ y : Z2Pow l, |walshCharFun ν y| = |walshCharFun μ y| := by
  rw [areEquivalent_iff]
  constructor
  · intro h y
    have hy := h (z2CircleChar y) continuous_of_discreteTopology
    rw [walshCharFun_eq_charFun ν y, walshCharFun_eq_charFun μ y,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hy
    exact hy
  · intro h ψ _
    rcases exists_z2CircleChar_eq ψ with ⟨y, rfl⟩
    rw [walshCharFun_eq_charFun ν y, walshCharFun_eq_charFun μ y,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact h y

/-- Because every element of $\mathbb{Z}_2^l$ has order dividing $2$, central symmetry is the
identity and $\mu \in TEC(\mathbb{Z}_2^l)$ means every equivalent probability measure is a
shift of $\mu$. -/
theorem hasTrivialEquivalenceClass_z2Pow_iff {l : ℕ} [TopologicalSpace (Z2Pow l)]
    [DiscreteTopology (Z2Pow l)] (μ : Measure (Z2Pow l)) :
    HasTrivialEquivalenceClass μ ↔
      IsProbabilityMeasure μ ∧
        ∀ ν : Measure (Z2Pow l), IsProbabilityMeasure ν →
          (∀ y : Z2Pow l, |walshCharFun ν y| = |walshCharFun μ y|) →
          ∃ x : Z2Pow l, ν = shiftMeasure μ x := by
  have hneg : ∀ ρ : Measure (Z2Pow l), negMeasure ρ = ρ := by
    intro ρ
    have hid : (Neg.neg : Z2Pow l → Z2Pow l) = id := funext z2Pow_neg_eq_self
    rw [negMeasure_def, hid, Measure.map_id]
  rw [hasTrivialEquivalenceClass_iff]
  refine and_congr_right fun hμ ↦ ?_
  constructor
  · intro h ν hν heq
    rcases h ν hν ((areEquivalent_z2Pow_iff μ ν).mpr heq) with ⟨x, hx | hx⟩
    · exact ⟨x, hx⟩
    · rw [hneg] at hx; exact ⟨x, hx⟩
  · intro h ν hν heq
    rcases h ν hν ((areEquivalent_z2Pow_iff μ ν).mp heq) with ⟨x, hx⟩
    exact ⟨x, Or.inl hx⟩

/-- Character orthogonality on $\mathbb{Z}_2^l$: $\sum_{y \in \mathbb{Z}_2^l} (x, y)$ equals
$2^l$ when $x = 0$ and $0$ otherwise. -/
theorem sum_z2Sign_eq {l : ℕ} (x : Z2Pow l) :
    ∑ y : Z2Pow l, z2Sign x y = if x = 0 then (2 : ℝ) ^ l else 0 := by
  split_ifs with hx
  · subst hx
    simp [Fintype.card_pi, ZMod.card]
  · have hcoord : ∃ i₀ : Fin l, x i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    rcases hcoord with ⟨i₀, hi₀⟩
    have hxi₀ : x i₀ = 1 := by
      generalize h : x i₀ = b at hi₀ ⊢
      fin_cases b
      · exact absurd rfl hi₀
      · rfl
    let e : Z2Pow l := Pi.single i₀ 1
    have hxe : z2Sign x e = -1 := by
      have hsum : ∑ i : Fin l, x i * e i = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [e, hxi₀]
        · intro i _ hne; simp [e, Pi.single_eq_of_ne hne]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      rw [z2Sign_def, hsum]
      simp
    have hshift : ∑ y : Z2Pow l, z2Sign x (y + e) = ∑ y : Z2Pow l, z2Sign x y :=
      Equiv.sum_comp (Equiv.addRight e) (fun y ↦ z2Sign x y)
    have hneg : ∑ y : Z2Pow l, z2Sign x (y + e) = -∑ y : Z2Pow l, z2Sign x y := by
      simp_rw [z2Sign_add_right, hxe, mul_neg_one, Finset.sum_neg_distrib]
    linarith

/-- Walsh-Hadamard Fourier inversion on $\mathbb{Z}_2^l$. -/
theorem walsh_inversion_z2Pow {l : ℕ} (μ : Measure (Z2Pow l)) (x : Z2Pow l) :
    ∑ y : Z2Pow l, walshCharFun μ y * z2Sign x y = (2 : ℝ) ^ l * μ.real {x} := by
  simp_rw [walshCharFun_def, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hterm : ∀ z : Z2Pow l,
      ∑ y : Z2Pow l, μ.real {z} * (z2Sign z y * z2Sign x y) =
        if z = x then (2 : ℝ) ^ l * μ.real {x} else 0 := by
    intro z
    rw [← Finset.mul_sum]
    simp_rw [← z2Sign_add_left, sum_z2Sign_eq]
    have hzx : z + x = 0 ↔ z = x := by
      constructor
      · intro h; have := congrArg (fun w ↦ w + x) h; simpa using this
      · rintro rfl; exact z2Pow_add_self _
    by_cases heq : z = x
    · rw [heq]; simp [mul_comm]
    · have hne : z + x ≠ 0 := mt hzx.mp heq
      simp [heq, hne]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Uniqueness of finite measures on $\mathbb{Z}_2^l$ determined by their Walsh-Hadamard
characteristic function. -/
theorem measure_eq_of_walshCharFun_eq {l : ℕ} {μ ν : Measure (Z2Pow l)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ y : Z2Pow l, walshCharFun μ y = walshCharFun ν y) : μ = ν := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hinv : (2 : ℝ) ^ l * μ.real {x} = (2 : ℝ) ^ l * ν.real {x} := by
    rw [← walsh_inversion_z2Pow μ x, ← walsh_inversion_z2Pow ν x]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [h y]
  have hreal : μ.real {x} = ν.real {x} :=
    mul_left_cancel₀ (pow_ne_zero l (by norm_num)) hinv
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {x}) (measure_ne_top ν {x})).mp hreal

/-- Point mass of a shifted measure $\mu_x$ on $\mathbb{Z}_2^l$. -/
theorem shiftMeasure_z2Pow_singleton {l : ℕ} (μ : Measure (Z2Pow l)) (x z : Z2Pow l) :
    shiftMeasure μ x {z} = μ {z + x} := by
  rw [shiftMeasure_apply μ x (MeasurableSet.singleton z)]
  congr 1
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hw; rw [← hw, sub_add_cancel]
  · intro hw; rw [hw, add_sub_cancel_right]

/-- Real-valued point mass of a shifted measure $\mu_x$ on $\mathbb{Z}_2^l$. -/
@[simp]
theorem shiftMeasure_z2Pow_real_singleton {l : ℕ} (μ : Measure (Z2Pow l)) (x z : Z2Pow l) :
    (shiftMeasure μ x).real {z} = μ.real {z + x} := by
  rw [Measure.real_def, shiftMeasure_z2Pow_singleton, Measure.real_def]

/-- Walsh-Hadamard transform of a shifted measure $\mu_{x_0}$ on $\mathbb{Z}_2^l$. -/
theorem walshCharFun_shiftMeasure {l : ℕ} (μ : Measure (Z2Pow l)) (x₀ y : Z2Pow l) :
    walshCharFun (shiftMeasure μ x₀) y = z2Sign x₀ y * walshCharFun μ y := by
  rw [walshCharFun_def, walshCharFun_def, Finset.mul_sum]
  have hrew : ∑ z : Z2Pow l, (shiftMeasure μ x₀).real {z} * z2Sign z y =
      ∑ z : Z2Pow l, μ.real {z + x₀} * z2Sign ((z + x₀) + x₀) y := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [shiftMeasure_z2Pow_real_singleton, z2Pow_add_cancel_right]
  rw [hrew]
  refine (Equiv.sum_comp (Equiv.addRight x₀)
    (fun w ↦ μ.real {w} * z2Sign (w + x₀) y)).trans ?_
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [z2Sign_add_left]
  ring

private lemma convolutionPower_apply_univ {X : Type*} [AddCommGroup X] [MeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] [MeasurableAdd₂ X] (k : ℕ) :
    ρ.convolutionPower k Set.univ = ρ Set.univ ^ k := by
  induction k with
  | zero => simp [Measure.convolutionPower_zero]
  | succ k ih =>
    have : IsFiniteMeasure (ρ.convolutionPower k) :=
      Measure.isFiniteMeasure_convolutionPower ρ k
    rw [Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod, ih, pow_succ]

/-- Characteristic function of the generalized Poisson distribution $\Pi_\rho$ on an additive
abelian group: $\widehat{\Pi}_\rho(y) = \exp\left(\int_X ((x, y) - 1)\,\rho(dx)\right)$. -/
theorem charFun_generalizedPoisson {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableAdd₂ X] [MeasurableSingletonClass X]
    (ρ : Measure X) [IsFiniteMeasure ρ] (y : AddChar X Circle) (hy : Continuous y) :
    charFun (generalizedPoisson ρ) y = Complex.exp (∫ x, ((y x : ℂ) - 1) ∂ρ) := by
  let ν : ℕ → Measure X := fun k ↦
    ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) • ρ.convolutionPower k
  have hν_univ : ∀ k : ℕ, ν k Set.univ =
      ENNReal.ofReal ((ρ.real Set.univ) ^ k / (Nat.factorial k : ℝ)) := by
    intro k
    dsimp [ν]
    rw [smul_apply, convolutionPower_apply_univ ρ k, smul_eq_mul, div_eq_inv_mul,
      ENNReal.ofReal_mul (by positivity), Measure.real_def,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ)]
  have hfin_sum : IsFiniteMeasure (Measure.sum ν) := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [hν_univ]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (Real.summable_pow_div_factorial _)]
    exact ENNReal.ofReal_lt_top
  have hmeas : StronglyMeasurable (fun x : X ↦ (y x : ℂ)) :=
    (continuous_subtype_val.comp hy).stronglyMeasurable
  have hint_sum : Integrable (fun x : X ↦ (y x : ℂ)) (Measure.sum ν) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    exact (Circle.norm_coe _).le
  have hint_ρ : Integrable (fun x : X ↦ (y x : ℂ)) ρ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    exact (Circle.norm_coe _).le
  rw [charFun_def, generalizedPoisson_eq_sum, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), integral_sum_measure hint_sum]
  have hterm : ∀ k : ℕ,
      ∫ x, (y x : ℂ) ∂ν k = (charFun ρ y) ^ k / (Nat.factorial k : ℂ) := by
    intro k
    dsimp [ν]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), ← charFun_def,
      charFun_convolutionPower ρ y hy k, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_inv_mul]
  simp_rw [hterm]
  have hexp_sum : ∑' k : ℕ, (charFun ρ y) ^ k / (Nat.factorial k : ℂ) =
      Complex.exp (charFun ρ y) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp_sum, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
  congr 1
  rw [integral_sub hint_ρ (integrable_const (1 : ℂ)), integral_const, Complex.real_smul,
    mul_one, ← charFun_def, sub_eq_neg_add]

/-- Complex characteristic function of the generalized Poisson distribution $\Pi_\rho$ on
$\mathbb{Z}_2^l$. -/
theorem charFun_generalizedPoisson_z2Pow {l : ℕ} (ρ : Measure (Z2Pow l))
    [IsFiniteMeasure ρ] (y : Z2Pow l) :
    charFun (generalizedPoisson ρ) (z2CircleChar y) =
      Complex.exp (∑ x : Z2Pow l, (ρ.real {x} : ℂ) * ((z2Sign x y : ℂ) - 1)) := by
  let _ : TopologicalSpace (Z2Pow l) := ⊥
  let _ : DiscreteTopology (Z2Pow l) := ⟨rfl⟩
  let _ : BorelSpace (Z2Pow l) :=
    ⟨le_antisymm (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
      (fun s _ ↦ MeasurableSet.of_discrete)⟩
  have hint : Integrable (fun x : Z2Pow l ↦ ((z2CircleChar y x : Circle) : ℂ) - 1) ρ :=
    Integrable.of_finite
  rw [charFun_generalizedPoisson ρ (z2CircleChar y) continuous_of_discreteTopology,
    integral_fintype hint]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [z2CircleChar_coe_apply, Complex.real_smul]

/-- Real Walsh-Hadamard characteristic function of the generalized Poisson distribution
$\Pi_\rho$ on $\mathbb{Z}_2^l$. -/
theorem walshCharFun_generalizedPoisson {l : ℕ} (ρ : Measure (Z2Pow l))
    [IsFiniteMeasure ρ] (y : Z2Pow l) :
    walshCharFun (generalizedPoisson ρ) y =
      Real.exp (∑ x : Z2Pow l, ρ.real {x} * (z2Sign x y - 1)) := by
  have hprob : IsProbabilityMeasure (generalizedPoisson ρ) :=
    generalizedPoisson_isProbabilityMeasure ρ
  have h := congrArg Complex.re (charFun_generalizedPoisson_z2Pow ρ y)
  rw [walshCharFun_eq_charFun, Complex.ofReal_re] at h
  have hre : (∑ x : Z2Pow l, (ρ.real {x} : ℂ) * ((z2Sign x y : ℂ) - 1)).re =
      ∑ x : Z2Pow l, ρ.real {x} * (z2Sign x y - 1) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    norm_cast
  have him : (∑ x : Z2Pow l, (ρ.real {x} : ℂ) * ((z2Sign x y : ℂ) - 1)).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    norm_cast
  rw [h, Complex.exp_re, hre, him, Real.cos_zero, mul_one]

end Z2PowFourier

section Z2CubeTransforms

/-- Left inverse to `cubeElem : Fin 8 → Z2Cube`. -/
def cubeIndex (x : Z2Cube) : Fin 8 :=
  match x 0, x 1, x 2 with
  | 0, 0, 0 => 0
  | 1, 0, 0 => 1
  | 0, 1, 0 => 2
  | 0, 0, 1 => 3
  | 1, 1, 0 => 4
  | 1, 0, 1 => 5
  | 0, 1, 1 => 6
  | 1, 1, 1 => 7

@[simp]
theorem cubeIndex_cubeElem (i : Fin 8) : cubeIndex (cubeElem i) = i := by
  fin_cases i <;> decide

@[simp]
theorem cubeElem_cubeIndex (x : Z2Cube) : cubeElem (cubeIndex x) = x := by
  generalize h0 : x 0 = b0
  generalize h1 : x 1 = b1
  generalize h2 : x 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
    · have hx : x = ![x 0, x 1, x 2] := by funext j; fin_cases j <;> rfl
      rw [hx, h0, h1, h2]
      decide

/-- Explicit bijection `Fin 8 ≃ Z2Cube` induced by `cubeElem`. -/
def cubeElemEquiv : Fin 8 ≃ Z2Cube where
  toFun := cubeElem
  invFun := cubeIndex
  left_inv := cubeIndex_cubeElem
  right_inv := cubeElem_cubeIndex

/-- Reindexing a sum over `Z2Cube` by `Fin 8`. -/
theorem sum_z2Cube_eq_sum_fin8 {M : Type*} [AddCommMonoid M] (f : Z2Cube → M) :
    ∑ x : Z2Cube, f x = ∑ i : Fin 8, f (cubeElem i) :=
  (Equiv.sum_comp cubeElemEquiv f).symm

/-- Explicit Walsh-Hadamard expansion (`eq4`) in terms of the point masses $a_0, \ldots, a_7$. -/
theorem walshCharFun_z2Cube_eq (μ : Measure Z2Cube) (y : Z2Cube) :
    walshCharFun μ y = ∑ i : Fin 8, mass μ i * z2Sign (cubeElem i) y := by
  rw [walshCharFun_def, sum_z2Cube_eq_sum_fin8]
  simp_rw [mass_def]

private lemma z2Sign_cubeElem_eq (i j : Fin 8) :
    z2Sign (cubeElem i) (cubeElem j) =
      (#[#[1, 1, 1, 1, 1, 1, 1, 1],
         #[1, -1, 1, 1, -1, -1, 1, -1],
         #[1, 1, -1, 1, -1, 1, -1, -1],
         #[1, 1, 1, -1, 1, -1, -1, -1],
         #[1, -1, -1, 1, 1, -1, -1, 1],
         #[1, -1, 1, -1, -1, 1, -1, 1],
         #[1, 1, -1, -1, -1, -1, 1, 1],
         #[1, -1, -1, -1, 1, 1, 1, -1]][i.1]!)[j.1]! := by
  rw [z2Sign_def]
  fin_cases i <;> fin_cases j <;> split_ifs with h <;> first | contradiction | rfl

/-- Explicit $8$-coordinate evaluation of `walshCharFun μ` at $x_0, \ldots, x_7$. -/
theorem walshCharFun_z2Cube_eval (μ : Measure Z2Cube) :
    walshCharFun μ x₀ = mass μ 0 + mass μ 1 + mass μ 2 + mass μ 3 +
      mass μ 4 + mass μ 5 + mass μ 6 + mass μ 7 ∧
    walshCharFun μ x₁ = mass μ 0 - mass μ 1 + mass μ 2 + mass μ 3 -
      mass μ 4 - mass μ 5 + mass μ 6 - mass μ 7 ∧
    walshCharFun μ x₂ = mass μ 0 + mass μ 1 - mass μ 2 + mass μ 3 -
      mass μ 4 + mass μ 5 - mass μ 6 - mass μ 7 ∧
    walshCharFun μ x₃ = mass μ 0 + mass μ 1 + mass μ 2 - mass μ 3 +
      mass μ 4 - mass μ 5 - mass μ 6 - mass μ 7 ∧
    walshCharFun μ x₄ = mass μ 0 - mass μ 1 - mass μ 2 + mass μ 3 +
      mass μ 4 - mass μ 5 - mass μ 6 + mass μ 7 ∧
    walshCharFun μ x₅ = mass μ 0 - mass μ 1 + mass μ 2 - mass μ 3 -
      mass μ 4 + mass μ 5 - mass μ 6 + mass μ 7 ∧
    walshCharFun μ x₆ = mass μ 0 + mass μ 1 - mass μ 2 - mass μ 3 -
      mass μ 4 - mass μ 5 + mass μ 6 + mass μ 7 ∧
    walshCharFun μ x₇ = mass μ 0 - mass μ 1 - mass μ 2 - mass μ 3 +
      mass μ 4 + mass μ 5 + mass μ 6 - mass μ 7 := by
  change
    walshCharFun μ (cubeElem 0) = _ ∧
    walshCharFun μ (cubeElem 1) = _ ∧
    walshCharFun μ (cubeElem 2) = _ ∧
    walshCharFun μ (cubeElem 3) = _ ∧
    walshCharFun μ (cubeElem 4) = _ ∧
    walshCharFun μ (cubeElem 5) = _ ∧
    walshCharFun μ (cubeElem 6) = _ ∧
    walshCharFun μ (cubeElem 7) = _
  simp only [walshCharFun_z2Cube_eq, Fin.sum_univ_eight, z2Sign_cubeElem_eq]
  norm_num
  repeat' constructor <;> trivial

end Z2CubeTransforms

section CubeMeasureAPI

private lemma cubeIndex_eq_of_cubeElem {x : Z2Cube} {i : Fin 8} (h : cubeElem i = x) :
    cubeIndex x = i := by
  rw [← h, cubeIndex_cubeElem]

@[simp] lemma cubeIndex_x₀ : cubeIndex x₀ = 0 := cubeIndex_eq_of_cubeElem (cubeElem_def 0)
@[simp] lemma cubeIndex_x₁ : cubeIndex x₁ = 1 := cubeIndex_eq_of_cubeElem (cubeElem_def 1)
@[simp] lemma cubeIndex_x₂ : cubeIndex x₂ = 2 := cubeIndex_eq_of_cubeElem (cubeElem_def 2)
@[simp] lemma cubeIndex_x₃ : cubeIndex x₃ = 3 := cubeIndex_eq_of_cubeElem (cubeElem_def 3)
@[simp] lemma cubeIndex_x₄ : cubeIndex x₄ = 4 := cubeIndex_eq_of_cubeElem (cubeElem_def 4)
@[simp] lemma cubeIndex_x₅ : cubeIndex x₅ = 5 := cubeIndex_eq_of_cubeElem (cubeElem_def 5)
@[simp] lemma cubeIndex_x₆ : cubeIndex x₆ = 6 := cubeIndex_eq_of_cubeElem (cubeElem_def 6)
@[simp] lemma cubeIndex_x₇ : cubeIndex x₇ = 7 := cubeIndex_eq_of_cubeElem (cubeElem_def 7)

private lemma cubeElem_injective : Function.Injective cubeElem :=
  Function.LeftInverse.injective cubeIndex_cubeElem

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Probability measure on $\mathbb{Z}_2^3$ assigning point mass $a_i$ to $x_i$ for
$i \in \{0, \ldots, 7\}$. -/
noncomputable def cubeMeasure (a : Fin 8 → ℝ) (_ha_nonneg : ∀ i, 0 ≤ a i)
    (_ha_sum : ∑ i, a i = 1) : Measure Z2Cube :=
  ∑ i : Fin 8, ENNReal.ofReal (a i) • Measure.dirac (cubeElem i)

/-- Unfolding equation for `cubeMeasure`. -/
lemma cubeMeasure_def (a : Fin 8 → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = 1) :
    cubeMeasure a ha_nonneg ha_sum =
      ∑ i : Fin 8, ENNReal.ofReal (a i) • Measure.dirac (cubeElem i) := by
  rw [cubeMeasure]

instance instIsProbabilityMeasureCubeMeasure (a : Fin 8 → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_sum : ∑ i, a i = 1) :
    IsProbabilityMeasure (cubeMeasure a ha_nonneg ha_sum) where
  measure_univ := by
    rw [cubeMeasure_def, measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha_nonneg i), ha_sum, ENNReal.ofReal_one]

@[simp]
theorem cubeMeasure_mass (a : Fin 8 → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = 1)
    (i : Fin 8) :
    mass (cubeMeasure a ha_nonneg ha_sum) i = a i := by
  rw [mass_def, Measure.real_def, cubeMeasure_def, measure_finset_sum_apply]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 8)),
      (ENNReal.ofReal (a j) • Measure.dirac (cubeElem j)) {cubeElem i} =
        if j = i then ENNReal.ofReal (a i) else 0 := by
    intro j _
    rw [smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : cubeElem j ≠ cubeElem i := fun h ↦ hji (cubeElem_injective h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simpa using hne), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ i,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h),
    ENNReal.toReal_ofReal (ha_nonneg i)]

@[simp]
theorem cubeMeasure_real_singleton (a : Fin 8 → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_sum : ∑ i, a i = 1) (x : Z2Cube) :
    (cubeMeasure a ha_nonneg ha_sum).real {x} = a (cubeIndex x) := by
  have hx := cubeMeasure_mass a ha_nonneg ha_sum (cubeIndex x)
  rwa [mass_def, cubeElem_cubeIndex] at hx

@[simp]
theorem cubeMeasure_real_finset (a : Fin 8 → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_sum : ∑ i, a i = 1) (S : Finset Z2Cube) :
    (cubeMeasure a ha_nonneg ha_sum).real (S : Set Z2Cube) = ∑ x ∈ S, a (cubeIndex x) := by
  rw [← sum_measureReal_singleton S]
  exact Finset.sum_congr rfl fun x _ ↦ cubeMeasure_real_singleton a ha_nonneg ha_sum x

/-- Real measure of a translated finite subset under `cubeMeasure`. -/
lemma cubeMeasure_real_image_finset (a : Fin 8 → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_sum : ∑ i, a i = 1) (g : Z2Cube) (S : Finset Z2Cube) :
    (cubeMeasure a ha_nonneg ha_sum).real ((fun x ↦ g + x) '' (S : Set Z2Cube)) =
      ∑ x ∈ S.image (fun x ↦ g + x), a (cubeIndex x) := by
  rw [← Finset.coe_image, cubeMeasure_real_finset]

/-- Sum of a real-valued function over a two-element finset. -/
lemma sum_finset_two (f : Z2Cube → ℝ) {a b : Z2Cube} (hab : a ≠ b) :
    ∑ x ∈ ({a, b} : Finset Z2Cube), f x = f a + f b := by
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]

/-- Sum of a real-valued function over a four-element finset. -/
lemma sum_finset_four (f : Z2Cube → ℝ) {a b c d : Z2Cube}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ x ∈ ({a, b, c, d} : Finset Z2Cube), f x = f a + f b + f c + f d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton]
  ring

/-- Sufficient witness criterion for `InU`. -/
lemma inU_of_mem {μ : Measure Z2Cube} {E : Finset Z2Cube} {y : Z2Cube}
    (hy : y ∈ E) (hgt : 2 * μ.real {y} > μ.real (E : Set Z2Cube)) : InU μ E := by
  have hne : E.Nonempty := ⟨y, hy⟩
  have hle : μ.real {y} ≤ setMaxMass μ E := by
    rw [setMaxMass_of_nonempty μ hne]
    exact Finset.le_sup' (fun x ↦ μ.real {x}) hy
  rw [inU_iff]
  linarith

/-- Universal upper-bound criterion for `¬InU`. -/
lemma not_inU_of_forall {μ : Measure Z2Cube} {E : Finset Z2Cube} (hne : E.Nonempty)
    (hle : ∀ y ∈ E, 2 * μ.real {y} ≤ μ.real (E : Set Z2Cube)) : ¬InU μ E := by
  rw [inU_iff, not_lt]
  have hsup : setMaxMass μ E ≤ μ.real (E : Set Z2Cube) / 2 := by
    rw [setMaxMass_of_nonempty μ hne]
    refine Finset.sup'_le hne _ fun y hy ↦ ?_
    linarith [hle y hy]
  linarith

/-- Sufficient witness criterion for `InV`. -/
lemma inV_of_mem {μ : Measure Z2Cube} {E : Finset Z2Cube} {y : Z2Cube}
    (hy : y ∈ E) (hlt : 1 / 2 + 2 * μ.real {y} < μ.real (E : Set Z2Cube)) : InV μ E := by
  have hne : E.Nonempty := ⟨y, hy⟩
  have hle : setMinMass μ E ≤ μ.real {y} := by
    rw [setMinMass_of_nonempty μ hne]
    exact Finset.inf'_le (fun x ↦ μ.real {x}) hy
  rw [inV_iff]
  linarith

/-- Upper bound on `maxMass` from point-mass bounds. -/
lemma maxMass_le_of_forall {μ : Measure Z2Cube} {c : ℝ}
    (h : ∀ i : Fin 8, mass μ i ≤ c) : maxMass μ ≤ c := by
  rw [maxMass_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ h i

/-- Lower bound on `maxMass` from a single point mass. -/
lemma lt_maxMass_of_mem {μ : Measure Z2Cube} {c : ℝ} (i : Fin 8)
    (h : c < mass μ i) : c < maxMass μ := by
  rw [maxMass_def]
  exact lt_of_lt_of_le h (Finset.le_sup' (fun j : Fin 8 ↦ mass μ j) (Finset.mem_univ i))

end CubeMeasureAPI

end Papers.arxiv_2212_05325
